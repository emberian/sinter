#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Exercise the Linux decision socket with the real kernel frame generators."""
import concurrent.futures
import os
from pathlib import Path
import select
import socket
import stat
import subprocess
import sys
import tempfile


def check_kernel(tool, root):
    case = root / "Check.lean"
    case.write_text("""prelude
import Init.Prelude
noncomputable def down : Nat → Bool := Nat.rec true (fun _ prev => prev)
theorem ok : Eq (down 1100) true := Eq.refl true
""")
    env = dict(os.environ, LEAN_SINTER_TRACE="1", LEAN_SINTER_FUEL="512")
    env.pop("LEAN_SINTER_WORKER", None)
    env.pop("LEAN_SINTER_SOCKET", None)

    def run():
        p = subprocess.run([tool / "bin/lean", "-j1", case], env=env, cwd=root,
                           capture_output=True, text=True, timeout=30, check=True)
        assert "sinter: native worker_us=" in p.stderr, p.stderr
        return p.stderr

    assert "sinter: worker spawn" in run()
    env["LEAN_SINTER_SOCKET"] = str(root / "sinter.sock")
    for _ in range(2):
        log = run()
        assert "sinter: daemon connect_us=" in log and "sinter: worker spawn" not in log
    # A same-user listener with a different executable receives no frame.
    with socket.socket(socket.AF_UNIX) as listener:
        path = str(root / "other.sock")
        listener.bind(path)
        listener.listen()
        env["LEAN_SINTER_SOCKET"] = path
        log = run()
        assert "sinter: refusing decision socket" in log and "sinter: worker spawn" in log
        listener.settimeout(3)
        with listener.accept()[0] as rejected:
            assert rejected.recv(1) == b""


def check_lake(tool, root):
    project = root / "package"
    project.mkdir()
    tmp = project / "temp's runtime"
    tmp.mkdir()
    (project / "lakefile.toml").write_text('name = "trial"\n[[lean_lib]]\nname = "Trial"\n')
    src = project / "Trial"
    src.mkdir()
    base, proof = (root / "Check.lean").read_text().split("theorem ok")
    (src / "Base.lean").write_text(base)
    for name in ("A", "B"):
        (src / f"{name}.lean").write_text(f"prelude\nimport Trial.Base\ntheorem ok{name}{proof}")
    (src / "Bad.lean").write_text("def wrong : Bool := 1\n")
    env = dict(os.environ, LEAN_SINTER_TRACE="1", LEAN_SINTER_FUEL="512",
               LEAN_NUM_THREADS="2", TMPDIR=str(tmp))
    env.pop("LEAN_SINTER_SOCKET", None)
    env.pop("LEAN_SINTER_WORKER", None)
    for targets, success in [(["+Trial.A", "+Trial.B"], True), (["+Trial.Bad"], False)]:
        p = subprocess.run([tool / "bin/lake", "-v", "build", *targets], env=env, cwd=project,
                           capture_output=True, text=True, timeout=60)
        log = p.stdout + p.stderr
        assert (p.returncode == 0) == success, log
        assert log.count("sinter: daemon listening") == 1 and "sinter: worker spawn" not in log, log
        if success:
            assert log.count("sinter: daemon connect_us=") >= 2, log
            assert "sinter: daemon image hit" in log, log
        assert not list(tmp.glob("*/sinter.sock"))


def main():
    tool = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None
    worker = (tool / "providers/bin/sinterc" if tool else
              Path(os.environ.get("SINTERC", ".lake/build/bin/sinterc")).resolve())
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        path = str(root / "sinter.sock")
        cmd = [worker, "decide-daemon", "--socket", path]
        root.chmod(0o755)
        assert subprocess.run(cmd, timeout=10).returncode != 0
        root.chmod(0o700)
        for fixture in ("Large", "OpenFrames"):
            subprocess.run(["lake", "env", "lean", "--run",
                            f"tests/decide/{fixture}.lean", root], check=True)

        def frame(name):
            data = (root / name).read_bytes()
            return str(len(data)).encode() + b"\n" + data

        def connect():
            client = socket.socket(socket.AF_UNIX)
            client.settimeout(20)
            client.connect(path)
            return client

        def query(client, data, expected):
            client.sendall(data)
            got = client.recv(4, socket.MSG_WAITALL)
            assert got == b"R2" + expected + b"\n", (got, expected)

        def closed(swap):
            with connect() as client:
                data = frame("compact.sinterkv")
                if swap:
                    # Exchange the definitions of bit0 and bit1. The next
                    # request has identical bytes but a different answer.
                    zero, one = [b"\x04\0\0\0bit" + digit for digit in (b"0", b"1")]
                    assert data.count(zero) == data.count(one) == 1
                    data = data.replace(zero, b"SWAP").replace(one, zero).replace(b"SWAP", one)
                query(client, data, b"0")
                query(client, frame("again.sinterkv"), b"0" if swap else b"1")
                query(client, frame("bad.sinterkv"), b"?")
                query(client, frame("retained.sinterkv"), b"1" if swap else b"0")
                query(client, frame("duplicate.sinterkv"), b"x")

        with (root / "trace").open("w") as trace:
            child = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=trace,
                                     env=dict(os.environ, LEAN_SINTER_TRACE="1"))
            try:
                assert select.select([child.stdout], [], [], 10)[0]
                assert child.stdout.readline() == b"READY\n"
                assert stat.S_IMODE(os.stat(path).st_mode) == 0o600
                assert subprocess.run(cmd, timeout=10).returncode != 0
                with connect() as slow, connect() as exact:
                    slow.sendall(b"900\nMACH")
                    query(exact, frame("first"), b"=")
                    with concurrent.futures.ThreadPoolExecutor(4) as pool:
                        list(pool.map(closed, [False, True, False, True]))
                    query(exact, frame("delta"), b"=")
                    query(exact, frame("distinct"), b"!")
                    query(exact, frame("closed"), b"x")
                with connect() as client:
                    query(client, frame("delta"), b"x")
                with connect() as client:
                    client.sendall(b"67108865\n")
                    assert client.recv(1) == b""
                with connect() as client:
                    query(client, frame("first"), b"=")
                if tool:
                    check_kernel(tool, root)
            except Exception:
                print((root / "trace").read_text()[-3000:], file=sys.stderr)
                raise
            finally:
                child.terminate()
                child.wait(timeout=10)
        assert not os.path.exists(path)
        log = (root / "trace").read_text()
        assert "sinter: daemon decode hit" in log and "sinter: daemon stencil hit" in log
        # Simulate an interrupted Lake process with a client mid-frame.
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              env=dict(os.environ, LEAN_SINTER_LAKE="1")) as owned:
            try:
                assert select.select([owned.stdout], [], [], 10)[0]
                assert owned.stdout.readline() == b"READY\n"
                with connect() as stalled:
                    query(stalled, frame("first"), b"=")
                    stalled.sendall(b"900\nMACH")
                    owned.stdin.close()
                    assert owned.wait(timeout=10) == 0
                    assert not os.path.exists(path)
            finally:
                if owned.poll() is None:
                    owned.kill()
        if tool:
            check_lake(tool, root)
        print("PASS concurrent decision sessions, isolated declarations, framing and cleanup")


if __name__ == "__main__":
    main()
