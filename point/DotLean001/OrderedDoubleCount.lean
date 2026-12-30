import DotLean001.Covering
open Finset
open scoped BigOperators
namespace DotLean001
variable {α : Type*} [DecidableEq α]

def orderedPairs (s : Finset α) : Finset (α×α) :=
  (s.product s).filter (fun p => p.1≠p.2)
theorem ordered_pair_mem (s : Finset α) (x y : α) :
  (x,y)∈orderedPairs s ↔ x∈s ∧ y∈s ∧ x≠y := by
  simp [orderedPairs,and_assoc]
theorem ordered_pairs_card (s : Finset α) :
    (orderedPairs s).card=s.card*(s.card-1) := by
  have hset : orderedPairs s=s.biUnion (fun x => (s.erase x).image (fun y => (x,y))) := by
    ext p
    rcases p with ⟨x,y⟩
    simp [ordered_pair_mem,mem_biUnion,mem_erase] <;> tauto
  rw [hset,card_biUnion]
  · have he : (∑ x∈s, ((s.erase x).image (fun y => (x,y))).card)=∑ _x∈s,(s.card-1) := by
      apply sum_congr rfl
      intro x hx
      rw [card_image_of_injective _ (fun a b h => congrArg Prod.snd h),card_erase_of_mem hx]
    rw [he]
    simp [Nat.mul_comm]
  · intro a ha b hb hab
    simp only [Function.onFun,disjoint_left]
    intro z hza hzb
    obtain ⟨x,hx,he⟩ := mem_image.mp hza
    obtain ⟨y,hy,hf⟩ := mem_image.mp hzb
    exact hab ((congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm)

theorem weighted_ordered_intersection (B : Family b) (w : Fin b × Fin b → ℤ) :
  (∑ p∈orderedPairs (univ : Finset Point),
    ∑ q : Fin b × Fin b,
      if p.1∈B q.1 ∩ B q.2 ∧ p.2∈B q.1 ∩ B q.2 then w q else 0) =
   ∑ q : Fin b × Fin b, ((B q.1∩B q.2).card : ℤ)*(((B q.1∩B q.2).card : ℤ)-1)*w q := by
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [←sum_filter]
  have he :
    (orderedPairs (univ : Finset Point)).filter
      (fun p => p.1∈B q.1∩B q.2 ∧ p.2∈B q.1∩B q.2) =
    orderedPairs (B q.1∩B q.2) := by
    ext p
    rcases p with ⟨x,y⟩
    simp [ordered_pair_mem,and_assoc,and_left_comm,and_comm]
  rw [he]
  simp only [sum_const,nsmul_eq_mul,ordered_pairs_card]
  by_cases hz : (B q.1∩B q.2).card=0
  · simp [hz]
  · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤(B q.1∩B q.2).card),Nat.cast_one]

#print axioms ordered_pairs_card
#print axioms weighted_ordered_intersection
end DotLean001
