# SPDX-License-Identifier: AGPL-3.0-only
"""Sinter running Sinter's own passes on generated, data-dependent IR.

The SSA and ANF files call production definitions. Each iteration derives its
next input from the last pass result. The smoke oracles at 17 were computed
by stock Lean 4.37.1, including the initial seed and final checksum.
"""
from pathlib import Path


def stock_objects(paths, overrides=None):
    """Resolve imported Sinter oleans to Lake's native object files.

    A standalone test module still needs its own generated C file. For a
    warm partial rebuild, overrides maps dotted module names to paths of
    the freshly rebuilt objects. Resolve against the exact build in use.
    """
    result = []
    for item in paths:
        path = Path(item)
        if path.suffix != ".olean" or "/lib/lean/Sinter/" not in path.as_posix():
            continue
        root, rel = path.as_posix().rsplit("/lib/lean/", 1)
        module = rel.removesuffix(".olean").replace("/", ".")
        native = Path(root, "ir", rel).with_suffix(".c.o.export")
        result.append(str((overrides or {}).get(module, native)))
    return list(dict.fromkeys(result))


def _case(pack, expr, n, expected, description):
    code = Path(__file__).with_name("compiler").joinpath(pack + ".lean").read_text()
    code += f"""
def bench (n : Nat) : Nat :=
  (List.range n).foldl (fun h i => (h*19 + ({expr}) (h%8191+i) + 7)%1000000007) 31
"""
    return dict(source=code, n=n, small=17, expected=expected, family="analysis",
                description=description)


CASES = {
    "ssa-dom": _case("SSA", "WideSSA.dom", 360, 109100808,
                     "Compute ordered dominator rows on diamonds and cyclic graphs."),
    "ssa-token": _case("SSA", "WideSSA.token", 840, 79553877,
                       "Verify multi-block SSA with valid and invalid return registers."),
    "ssa-dce": _case("SSA", "WideSSA.dce", 650, 954637401,
                     "Eliminate dead slots, replay the checker and checksum the emitted slab."),
    "cfg-sparse": _case("SSA", "WideSSA.flow false", 98, 496101067,
                        "Propagate sparse high-numbered live registers across forward joins."),
    "cfg-loops": _case("SSA", "WideSSA.flow true", 71, 855537234,
                       "Compute live-in row sets on control flow with back edges."),
    "anf-prune": _case("ANF", "WideANF.prune", 4200, 804546990,
                       "Build, check and apply a reachable function-table relocation."),
    "anf-alpha": _case("ANF", "WideANF.alpha", 7400, 996386093,
                       "Freshen shadowed names across branches and validate binder hygiene."),
    "anf-liveness": _case("ANF", "WideANF.liveness", 8700, 240901944,
                          "Build expression liveness and query free names at each binding."),
    "anf-borrow": _case("ANF", "WideANF.borrow", 8200, 548976643,
                        "Decide array element borrowing and run ownership elaboration."),
    "anf-lower": _case("ANF", "WideANF.lower", 140, 15276504,
                       "Lower ownership-elaborated arithmetic to SSA and digest the instruction slab."),
}
