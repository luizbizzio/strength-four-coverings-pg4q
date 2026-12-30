import DotLean001.Counting
open Finset
open scoped BigOperators
namespace DotLean001

theorem point_sum (B : Family b) (h : IsCovering B) :
    (∑ x : Point, (through B {x}).card) = 40*b := by
  have z := extension_double_count B h.1 ∅
  simpa [through, Nat.mul_comm] using z

theorem regular_if_le_120 (B : Family b) (h : IsCovering B) (hb : b≤120)
    (x : Point) : (through B {x}).card = 40 := by
  have hb' := covering_exact_120_if_le B h hb
  have H : ∀ y : Point, 40 ≤ (through B {y}).card := fun y => point_min B h {y} (by simp)
  have hs := point_sum B h
  have hr : 40*b = 40*120 := by omega
  rw [hr] at hs
  by_contra hn
  have hx : 40 < (through B {x}).card := by have := H x; omega
  have hslt : (∑ y : Point, (40 : ℕ)) < ∑ y : Point, (through B {y}).card := by
    exact sum_lt_sum (fun y hy => H y) ⟨x, mem_univ x, hx⟩
  simp at hslt
  omega

theorem excess_pair_sum_through_point_lower (B : Family b) (h : IsCovering B)
    (hb : b≤120) (x : Point) :
    (∑ y ∈ (univ \ ({x} : Finset Point)),
        ((through B (insert y {x})).card - 13)) = 13 := by
  have he := extension_double_count B h.1 {x}
  have hr := regular_if_le_120 B h hb x
  simp [hr] at he
  have hpair : ∀ y ∈ (univ \ ({x} : Finset Point)),
      13 ≤ (through B (insert y {x})).card := by
    intro y hy
    exact pair_min B h _ (by
      rw [card_insert_of_not_mem (mem_sdiff.mp hy).2]
      simp)
  have heq :
      (∑ y ∈ (univ \ ({x} : Finset Point)),
        (((through B (insert y {x})).card - 13) + 13)) =
      ∑ y ∈ (univ \ ({x} : Finset Point)), (through B (insert y {x})).card := by
    apply sum_congr rfl
    intro y hy
    exact Nat.sub_add_cancel (hpair y hy)
  rw [sum_add_distrib] at heq
  rw [he] at heq
  simp [card_sdiff (subset_univ ({x} : Finset Point))] at heq
  omega

#print axioms regular_if_le_120
#print axioms excess_pair_sum_through_point_lower
end DotLean001
