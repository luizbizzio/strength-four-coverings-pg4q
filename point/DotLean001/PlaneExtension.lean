import DotLean001.TypedSearch
open Finset
open scoped BigOperators
namespace DotLean001
-- A line-point incidence function over the 13 labels.
theorem three_residue_equation (n total other : Int) (h : 3*n=34-total-other) :
    (34-total-other)%3=0 := by omega
theorem forced_multiplicity (n total other : Int) (h : 3*n=34-total-other) :
    n=(34-total-other)/3 := by omega

-- Once a true tight-pair link is relabelled to the canonical plane, the
-- multiplicity equation alone suffices for membership in the typed search.
theorem realized_tuple_in_index
    (a b c d : Nat) (A B C D : Sig) (m : Sig → Int)
    (ha : A.card=4+a) (hb : B.card=4+b) (hc : C.card=4+c) (hd : D.card=4+d)
    (hA : ∀ L∈planeSet,(L∩A).Nonempty)
    (hB : ∀ L∈planeSet,(L∩B).Nonempty)
    (hC : ∀ L∈planeSet,(L∩C).Nonempty)
    (hD : ∀ L∈planeSet,(L∩D).Nonempty)
    (hm : ∀ L∈planeSet, 3*m L =
       34-([A,B,C].map (typedExcess L)).sum-typedExcess L D) :
    (((A,B),C),D)∈typedIndexed a b c d := by
  apply (typed_indexed_math_iff a b c d A B C D).mpr
  refine ⟨(typedChoices_iff a A).mpr ⟨ha,hA⟩,
    (typedChoices_iff b B).mpr ⟨hb,hB⟩,
    (typedChoices_iff c C).mpr ⟨hc,hC⟩,
    (typedChoices_iff d D).mpr ⟨hd,hD⟩,?_⟩
  intro L hL
  exact three_residue_equation _ _ _ (hm L hL)
#print axioms realized_tuple_in_index
#print axioms forced_multiplicity
end DotLean001
