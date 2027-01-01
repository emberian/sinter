-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAbduction

/-!
Read-only inspection of one loaded Lean environment. The launcher controls
imports at startup. A request can only name an existing declaration. Each
inspection gets a fresh core state, metavariable context and heartbeat
counter. A search failure therefore cannot change the next request.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSession
open Lean

private def failure (id : Json) (code message : String) : Json :=
  Json.mkObj [("id",id),("ok",false),("error",Json.mkObj [("code",code),("message",message)])]

private def request (env : Environment) (j : Json) : IO Json := do
  let id := (j.getObjVal? "id").toOption.getD .null
  let .ok fields := j.getObj? | return failure id "request" "Expected a JSON object"
  unless fields.toList.all (fun p => ["id","name","budget"].contains p.1) do
    return failure id "request" "Expected name, optional id and optional budget"
  let .ok name := j.getObjValAs? String "name" | return failure id "name" "Expected a declaration name"
  if name.isEmpty || name.utf8ByteSize > 1024 || (name.splitOn ".").any (·.isEmpty) then
    return failure id "name" "Expected a nonempty dotted name up to 1024 bytes"
  let mut budget := 128
  if let .ok v := j.getObjVal? "budget" then
    let .ok n := v.getNat? | return failure id "budget" "Expected a natural number"
    if n > 4096 then return failure id "budget" "Budget exceeds 4096"
    budget := n
  let decl := name.toName
  if !env.contains decl then return failure id "unknown" s!"Unknown declaration {name}"
  try
    let (result,_,_) ← (ObservationAbduction.inspect decl budget).toIO
      {fileName := "<observation>", fileMap := default} {env}
    return Json.mkObj [("id",id),("ok",true),("result",result)]
  catch e =>
    return failure id "inspection" e.toString

/-- One self-contained query. Untrusted source terms are never elaborated. -/
def respond (env : Environment) (line : String) : IO Json := do
  match Json.parse line with
  | .error _ => return failure .null "json" "Invalid JSON"
  | .ok j => request env j

/-- The command elaborator redirects ordinary stdin and stdout. Open the
    launcher's two dedicated pipes explicitly. It bounds and decodes lines
    before they reach this process and closes the write end to finish. -/
def serve (env : Environment) : IO Unit := do
  IO.FS.withFile "/dev/stdin" .read fun input =>
    IO.FS.withFile "/dev/stdout" .append fun output => do
      output.putStrLn (Json.mkObj [("ready",true),("version",toJson 1)]).compress
      output.flush
      repeat
        let line ← input.getLine
        if line.isEmpty then break
        output.putStrLn (← respond env line).compress
        output.flush

end Sinter.Elab.ObservationSession
