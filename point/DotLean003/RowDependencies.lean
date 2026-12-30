/- Inspect proof expressions only. This tooling establishes no mathematical lemma. -/
import DotLean003.RowPointGlobal
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace RowAudit

partial def exprDeps (e : Expr) (s : Std.HashSet Name) : Std.HashSet Name :=
  match e with
  | .const n _ => s.insert n
  | .app f a => exprDeps a (exprDeps f s)
  | .lam _ d b _ => exprDeps b (exprDeps d s)
  | .forallE _ d b _ => exprDeps b (exprDeps d s)
  | .letE _ t v b _ => exprDeps b (exprDeps v (exprDeps t s))
  | .mdata _ b => exprDeps b s
  | .proj n _ b => exprDeps b (s.insert n)
  | _ => s

def projectName (n : Name) : Bool :=
  n.toString.startsWith "DotLean" || n.toString.startsWith "_private.DotLean"

def valueDeps (ci : ConstantInfo) : Std.HashSet Name :=
  match ci with
  | .thmInfo v => exprDeps v.value (exprDeps v.type {})
  | .defnInfo v => exprDeps v.value (exprDeps v.type {})
  | .opaqueInfo v => exprDeps v.value (exprDeps v.type {})
  | ci => exprDeps ci.type {}

partial def reachable (env : Environment) (todo : List Name) (seen : Std.HashSet Name) :
    Std.HashSet Name :=
  match todo with
  | [] => seen
  | n::ns =>
    if !projectName n || seen.contains n then reachable env ns seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => reachable env ns seen
      | some ci => reachable env ((valueDeps ci).toList ++ ns) seen

run_cmd do
  let env ← getEnv
  for (label, target) in [
    ("row-bound", ``DotLean003.Signed.row_omission_contradiction_bound),
    ("row-core", ``DotLean003.Signed.all_tight_pairs_core_at_equality_row),
    ("row-lower", ``DotLean003.RowPointGlobal.C_strength4_lower_row)] do
    let deps := (reachable env [target] {}).toList.map Name.toString
    let sorted := deps.mergeSort (fun a b => decide (a ≤ b))
    liftIO <| IO.FS.writeFile ("dependencies-" ++ label ++ ".txt") (String.intercalate "\n" sorted ++ "\n")
    logInfo m!"DEPENDENCY_CLOSURE {label} {sorted.length}"

end RowAudit
