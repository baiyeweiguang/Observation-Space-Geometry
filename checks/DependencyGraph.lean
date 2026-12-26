import Audit
import PathAudit
import StereoAudit
import OSGFull
import OSGF
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names ← IO.FS.lines "checks/declarations.txt"
  let mut todo := names.map fun s => s.toName
  let mut seen : Std.HashSet Name := {}
  let file ← IO.FS.Handle.mk ((← IO.getEnv "OSG_DEP_GRAPH").getD "checks/dependencies.tsv") .write
  repeat
    let some nm := todo.back? | break
    todo := todo.pop
    if seen.contains nm then continue
    seen := seen.insert nm
    let some ci := env.find? nm | throwError "no constant {nm}"
    let mut line := nm.toString
    if let .axiomInfo _ := ci then
      line := line ++ "\t#axiom"
    else
      for d in ci.getUsedConstantsAsSet do
        if !(seen.contains d) then todo := todo.push d
        line := line ++ "\t" ++ d.toString
    file.putStrLn line
  file.flush
  IO.println s!"{names.size} requested, {seen.size} dependencies checked"
