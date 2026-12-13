/- Inventory every local module, including private declarations, and report
   transitive axiom dependencies. The Lake project is trusted input. -/
import Lean

open Lean

structure Request where
  modules : Array String
  theorems : Array String
  deriving FromJson

def audit (req : Request) : MetaM Json := do
  let env ← getEnv
  let sources ← getSrcSearchPath
  let modules ← req.modules.mapM fun (mod : String) => do
    let some idx := env.getModuleIdx? mod.toName | throwError "Missing module {mod}"
    let data := env.header.moduleData[idx]!
    let rows ← data.constants.mapM fun c => do
      unless env.getModuleIdxFor? c.name == some idx && (env.checked.get.find? c.name).isSome do
        throwError "Missing or shadowed declaration {c.name} in {mod}"
      let theoremDecl := match c with
        | .thmInfo _ => true
        | _ => false
      return Json.mkObj [
        ("name", toJson c.name.toString),
        ("theorem", toJson theoremDecl),
        ("axioms", toJson ((← collectAxioms c.name).map (·.toString)))]
    return Json.mkObj [
      ("module", toJson mod),
      ("source", toJson (← findLean sources mod.toName).toString),
      ("olean", toJson (← findOLean mod.toName).toString),
      ("names", toJson (data.constNames.map (·.toString))),
      ("declarations", toJson rows)]
  let endpoints ← req.theorems.mapM fun (name : String) => do
    let .thmInfo _ ← getConstInfo name.toName | throwError "Expected theorem {name}"
    return (name, toJson ((← collectAxioms name.toName).map (·.toString)))
  return Json.mkObj [("modules", toJson modules), ("endpoints", Json.mkObj endpoints.toList)]

unsafe def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let req : Request ← IO.ofExcept (Json.parse input >>= fromJson?)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := req.modules.map fun name => {module := name.toName : Import}
  let env ← importModules imports {} (level := .private) (loadExts := true) (leakEnv := true)
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  let report ← (audit req).run'.toIO' ctx {env}
  IO.println report.compress
