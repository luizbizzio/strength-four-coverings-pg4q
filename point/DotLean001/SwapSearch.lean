import DotLean001.TypedSearch
open Finset
namespace DotLean001

def swapLast (x : Prefix × Sig) : Prefix × Sig := ((x.1.1,x.2),x.1.2)
theorem swapLast_involutive : Function.Involutive swapLast := by
  rintro ⟨⟨⟨A,B⟩,C⟩,D⟩
  rfl
def swapLastEmbedding : (Prefix × Sig) ↪ (Prefix × Sig) :=
  ⟨swapLast,swapLast_involutive.injective⟩

theorem typed_swap_exact (a b c d : Nat) :
  (typedIndexed a b c d).map swapLastEmbedding = typedIndexed a b d c := by
  ext x
  rcases x with ⟨⟨⟨A,B⟩,D⟩,C⟩
  have hm : (((A,B),D),C)∈(typedIndexed a b c d).map swapLastEmbedding ↔
        (((A,B),C),D)∈typedIndexed a b c d := by
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := mem_map.mp hx
      have he' : swapLast y=(((A,B),D),C) := he
      have hy' : y=(((A,B),C),D) := by
        have h := congrArg swapLast he'
        rw [swapLast_involutive y] at h
        exact h
      exact hy' ▸ hy
    · intro hx
      exact mem_map.mpr ⟨(((A,B),C),D),hx,rfl⟩
  rw [hm,typed_indexed_math_iff,typed_indexed_math_iff]
  have heq : (∀ L∈planeSet, (34-([A,B,C].map (typedExcess L)).sum-typedExcess L D)%3=0) ↔
      (∀ L∈planeSet, (34-([A,B,D].map (typedExcess L)).sum-typedExcess L C)%3=0) := by
    have hs (L : Sig) : 34-([A,B,C].map (typedExcess L)).sum-typedExcess L D =
        34-([A,B,D].map (typedExcess L)).sum-typedExcess L C := by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring
    simp only [hs]
  rw [heq]
  tauto

theorem typed_swap_card (a b c d : Nat) :
    (typedIndexed a b c d).card=(typedIndexed a b d c).card := by
  rw [←typed_swap_exact a b c d,card_map]
#print axioms typed_swap_exact
#print axioms typed_swap_card
end DotLean001
