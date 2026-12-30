import DotLean001.ActualFinalClosure
import DotLean001.UpperBound
open Finset
namespace DotLean001
-- Assembly lemma only: the premise is not assumed or discharged here.
-- The eventual C120_exact must apply this with an actual proof that no
-- hypothetical 120-block covering exists.
theorem exact_from_no_120 (hno : ∀ B : Family 120, IsCovering B → False) :
    coveringNumber 120 40 4 = 121 := by
  apply exact120_iff_lower_upper
  refine ⟨explicit_upper,?_⟩
  intro n B hB
  by_contra! hn
  have he := covering_exact_120_if_le B hB (by omega)
  subst n
  exact hno B hB
#print axioms exact_from_no_120
end DotLean001
