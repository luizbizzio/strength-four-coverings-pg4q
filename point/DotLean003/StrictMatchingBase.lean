import Mathlib
open Finset
open scoped BigOperators
namespace DotLean003.Strict
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]

def load (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ) (v : PLabel) : ℝ :=
  ∑ B ∈ E, if v ∈ B then w B else 0

def supportDegree (E : Finset (Finset PLabel)) (v : PLabel) : Nat :=
 (E.filter (fun A => v ∈ A)).card
noncomputable def saturated (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ) : Finset PLabel :=
 univ.filter (fun v => load E w v=1)

end DotLean003.Strict
