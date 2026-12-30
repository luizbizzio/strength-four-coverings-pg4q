import DotLean001.TypedSearch
open Finset
namespace DotLean001
theorem plane_count : planeSet.card=13 := by decide
theorem plane_lines_size : ∀ L∈planeSet, L.card=4 := by
  intro L h
  simp [planeSet,orderedPlane] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst L <;> decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem plane_pair_unique :
  ∀ i j : Fin 13, i≠j → (planeSet.filter (fun L => i∈L ∧ j∈L)).card=1 := by decide
#print axioms plane_lines_size
#print axioms plane_pair_unique
end DotLean001
