import DotLean001.NormalRep
import DotLean001.Explicit
namespace DotLean001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover05 : ∀ (j : Fin 11) (x : Point),
    dot (normal (⟨55+j.val, by omega⟩ : Fin 121)) (pointVec x) = 0 →
    x ∈ explicitBlock (⟨55+j.val, by omega⟩ : Fin 121) := by
  decide
#print axioms cover05
end DotLean001
