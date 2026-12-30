import DotLean001.StarWeighted
import DotLean001.TreeCount
open Finset
open scoped BigOperators
namespace DotLean001
abbrev PairSig := Sig×Sig
def restrictedIndex (ps : Finset PairSig) (c d : Nat) : Finset (Prefix×Sig) :=
  indexedSearch (ps.product (typedChoices c)) (typedChoices d) typedKey prefixTarget

theorem restricted_iff (ps : Finset PairSig) (c d : Nat) (A B C D : Sig) :
   (((A,B),C),D)∈restrictedIndex ps c d ↔
   (A,B)∈ps ∧ C∈typedChoices c ∧ D∈typedChoices d ∧
      (∀ L∈planeSet, (34-([A,B,C].map (typedExcess L)).sum-typedExcess L D)%3=0) := by
  unfold restrictedIndex
  rw [indexedSearch_eq_direct]
  simp [directSearch,prefixTarget,typed_residue_exact,and_assoc]

theorem full_restricted (a b c d : Nat) :
  typedIndexed a b c d = restrictedIndex ((typedChoices a).product (typedChoices b)) c d := rfl

theorem member_restricted (a b c d : Nat) (ps : Finset PairSig) (x : Prefix×Sig)
    (hx : x∈typedIndexed a b c d) (hp : x.1.1∈ps) :
    x∈restrictedIndex ps c d := by
  rcases x with ⟨⟨⟨A,B⟩,C⟩,D⟩
  obtain ⟨hA,hB,hC,hD,hr⟩ := (typed_indexed_math_iff a b c d A B C D).mp hx
  exact (restricted_iff ps c d A B C D).mpr ⟨hp,hC,hD,hr⟩

theorem restricted_swap_exact (ps : Finset PairSig) (c d : Nat) :
  (restrictedIndex ps c d).map swapLastEmbedding = restrictedIndex ps d c := by
  ext x
  rcases x with ⟨⟨⟨A,B⟩,D⟩,C⟩
  have hm : (((A,B),D),C)∈(restrictedIndex ps c d).map swapLastEmbedding ↔
        (((A,B),C),D)∈restrictedIndex ps c d := by
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := mem_map.mp hx
      have he' : swapLast y=(((A,B),D),C) := he
      have hyn : y=(((A,B),C),D) := by
        have h := congrArg swapLast he'
        rw [swapLast_involutive y] at h
        exact h
      exact hyn ▸ hy
    · intro hx
      exact mem_map.mpr ⟨(((A,B),C),D),hx,rfl⟩
  rw [hm,restricted_iff,restricted_iff]
  have hres : (∀ L∈planeSet, (34-([A,B,C].map (typedExcess L)).sum-typedExcess L D)%3=0) ↔
      (∀ L∈planeSet, (34-([A,B,D].map (typedExcess L)).sum-typedExcess L C)%3=0) := by
    have hs (L : Sig) : 34-([A,B,C].map (typedExcess L)).sum-typedExcess L D =
        34-([A,B,D].map (typedExcess L)).sum-typedExcess L C := by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring
    simp only [hs]
  rw [hres]
  tauto

theorem restricted_swap_card (ps : Finset PairSig) (c d : Nat) :
   (restrictedIndex ps c d).card=(restrictedIndex ps d c).card := by
  rw [←restricted_swap_exact ps c d,card_map]

attribute [local irreducible] typedChoices buildIndex lookupIndex
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.constructorNameAsVariable false
theorem restricted_count (ps : Finset PairSig) (c : Nat) :
  (restrictedIndex ps c 1).card = ∑ z∈ps, ∑ p : Fin 13,
    9*(lookupIndex (buildIndex (typedChoices c) typedKey) (starTarget z.1 z.2 p)).card := by
  rw [restricted_swap_card ps c 1]
  unfold restrictedIndex
  rw [indexed_count_by_prefix]
  change (∑ x∈(ps ×ˢ typedChoices 1), (lookupIndex (buildIndex (typedChoices c) typedKey) (prefixTarget x)).card) = _
  rw [Finset.sum_product]
  apply sum_congr rfl
  intro z hz
  exact weighted_star_sum z.1 z.2 c

theorem restricted_tree_count (ps : Finset PairSig) (c : Nat) (t : KeyTree)
    (ht : t.ordered) (hc : (t.expand : Multiset Nat)=codeList c) :
  (restrictedIndex ps c 1).card =
    ∑ z∈ps, ∑ p : Fin 13, 9*t.find (codedTarget (ternaryCode (typedKey z.1)) (ternaryCode (typedKey z.2)) p) := by
  rw [restricted_count]
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro p hp
  rw [code_lookup_count c _ (starTarget_length z.1 z.2 p) (starTarget_digits z.1 z.2 p)]
  rw [KeyTree.find_multiset_exact t ht (codeList c) hc,coded_star_target]

#print axioms restricted_iff
#print axioms restricted_tree_count
end DotLean001
