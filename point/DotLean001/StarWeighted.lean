import DotLean001.TypedLastIndex
import DotLean001.IndexedCount
import DotLean001.SwapSearch
import DotLean001.BucketSum
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.constructorNameAsVariable false
open Finset
open scoped BigOperators
namespace DotLean001

def starTarget (A B : Sig) (p : Fin 13) : List Int :=
 orderedPlane.map (fun L => (34-typedExcess L A-typedExcess L B-(if p∈L then 1 else 0))%3)

theorem star_target_eq (A B D : Sig) (p : Fin 13) (h : typedKey D=starKey p) :
    typedTarget [A,B,D]=starTarget A B p := by
  unfold typedKey starKey at h
  rw [map_eq_iff_pointwise] at h
  unfold typedTarget starTarget
  rw [map_eq_iff_pointwise]
  intro L hL
  have hres := h L hL
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  by_cases hp : p∈L
  · simp [hp] at hres ⊢
    omega
  · simp [hp] at hres ⊢
    omega

attribute [local irreducible] typedChoices buildIndex lookupIndex

theorem weighted_star_sum (A B : Sig) (c : Nat) :
    (∑ D ∈ typedChoices 1,
      (lookupIndex (buildIndex (typedChoices c) typedKey) (typedTarget [A,B,D])).card) =
    ∑ p : Fin 13, 9*(lookupIndex (buildIndex (typedChoices c) typedKey) (starTarget A B p)).card := by
  refine constant_bucket_sum (typedChoices 1) (univ : Finset (Fin 13)) typedKey starKey 9
    (fun D => (lookupIndex (buildIndex (typedChoices c) typedKey) (typedTarget [A,B,D])).card)
    (fun p => (lookupIndex (buildIndex (typedChoices c) typedKey) (starTarget A B p)).card) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨p,hp⟩ := last_key_range x hx
    exact ⟨p,mem_univ p,hp⟩
  · exact star_keys_distinct
  · intro p hp
    exact star_bucket_nine p
  · intro p hp D hD
    change (lookupIndex (buildIndex (typedChoices c) typedKey) (typedTarget [A,B,D])).card = (lookupIndex (buildIndex (typedChoices c) typedKey) (starTarget A B p)).card
    rw [star_target_eq A B D p ((lookupIndex_iff _ _ _ _).mp hD).2]

theorem reverse_index_count (a b c : Nat) :
    (typedIndexed a b c 1).card =
      ∑ A ∈ typedChoices a, ∑ B ∈ typedChoices b, ∑ p : Fin 13,
        9*(lookupIndex (buildIndex (typedChoices c) typedKey) (starTarget A B p)).card := by
  rw [typed_swap_card a b c 1,typed_count_by_prefix]
  change (∑ x ∈ ((typedChoices a ×ˢ typedChoices b) ×ˢ typedChoices 1), (lookupIndex (buildIndex (typedChoices c) typedKey) (prefixTarget x)).card) = _
  rw [Finset.sum_product, Finset.sum_product]
  simp only [prefixTarget,Prod.fst,Prod.snd]
  apply sum_congr rfl
  intro A ha
  apply sum_congr rfl
  intro B hb
  exact weighted_star_sum A B c

#print axioms star_target_eq
#print axioms weighted_star_sum
#print axioms reverse_index_count
end DotLean001
