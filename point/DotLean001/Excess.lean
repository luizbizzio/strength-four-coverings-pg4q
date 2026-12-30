import DotLean001.Regularity
open Finset
open scoped BigOperators
namespace DotLean001

theorem triple_excess_sum (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) :
    (∑ x ∈ (univ \ S), ((through B (insert x S)).card-4)) =
      22 + 38*((through B S).card-13) := by
  have hp := pair_min B h S hs
  have he := extension_double_count B h.1 S
  rw [hs] at he
  have hx : ∀ x ∈ (univ \ S), 4≤(through B (insert x S)).card := by
    intro x hxs
    exact triple_min B h _ (by rw [card_insert_of_not_mem (mem_sdiff.mp hxs).2, hs])
  have ht :
       (∑ x ∈ (univ \ S), (((through B (insert x S)).card-4) +4)) =
       ∑ x ∈ (univ \ S), (through B (insert x S)).card := by
    apply sum_congr rfl
    intro x hxs
    exact Nat.sub_add_cancel (hx x hxs)
  rw [sum_add_distrib, he] at ht
  simp [card_sdiff (subset_univ S), hs] at ht
  omega

theorem total_ordered_pair_excess (B : Family b) (h : IsCovering B) (hb : b≤120) :
    (∑ x : Point, ∑ y ∈ (univ \ ({x} : Finset Point)),
        ((through B (insert y {x})).card-13)) = 1560 := by
  simp_rw [excess_pair_sum_through_point_lower B h hb]
  norm_num

theorem pair_excess_le_13 (B : Family b) (h : IsCovering B) (hb : b≤120)
    (x y : Point) (hxy : y≠x) :
    (through B (insert y {x})).card-13 ≤ 13 := by
  have hrow := excess_pair_sum_through_point_lower B h hb x
  have hy : y ∈ (univ \ ({x} : Finset Point)) := by simp [hxy]
  have hr : (through B (insert y {x})).card-13 ≤
      ∑ z ∈ (univ \ ({x} : Finset Point)), ((through B (insert z {x})).card-13) :=
    single_le_sum (f := fun z : Point => (through B (insert z {x})).card - 13) (fun _ _ => Nat.zero_le _) hy
  rwa [hrow] at hr

#print axioms triple_excess_sum
#print axioms total_ordered_pair_excess
#print axioms pair_excess_le_13
end DotLean001
