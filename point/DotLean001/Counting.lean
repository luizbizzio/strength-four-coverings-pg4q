import DotLean001.Covering
open Finset
open scoped BigOperators
namespace DotLean001

theorem extension_double_count (B : Family b) (hsize : ∀ i, (B i).card = 40)
    (S : Finset Point) :
    (∑ x ∈ (univ \ S), (through B (insert x S)).card) =
      (through B S).card * (40-S.card) := by
  classical
  calc
    _ = ∑ x ∈ (univ \ S), ∑ i : Fin b, if insert x S ⊆ B i then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      simp [through, ← sum_filter]
    _ = ∑ i : Fin b, ∑ x ∈ (univ \ S), if insert x S ⊆ B i then 1 else 0 := by rw [sum_comm]
    _ = ∑ i : Fin b, if S ⊆ B i then 40-S.card else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases hS : S ⊆ B i
      · have hf : ((univ \ S).filter (fun x => insert x S ⊆ B i)) = B i \ S := by
          ext x
          simp [mem_filter, insert_subset_iff, hS, and_comm]
        rw [if_pos hS, ← sum_filter, hf]
        simp [card_sdiff hS, hsize]
      · have hn : ∀ x, ¬ insert x S ⊆ B i := by
          intro x hx
          exact hS (Subset.trans (subset_insert _ _) hx)
        simp [hS, hn]
    _ = _ := by
      rw [← sum_filter]
      simp [through]

theorem multiplicity_step (B : Family b) (hsize : ∀ i, (B i).card=40)
    (S : Finset Point) (m : ℕ)
    (h : ∀ x ∉ S, m ≤ (through B (insert x S)).card) :
    (120-S.card)*m ≤ (through B S).card*(40-S.card) := by
  rw [← extension_double_count B hsize S]
  calc
    _ = ∑ x ∈ (univ \ S), m := by simp [card_sdiff (subset_univ S)]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      exact h x (mem_sdiff.mp hx).2

theorem triple_min (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=3) : 4 ≤ (through B S).card := by
  have ht := multiplicity_step B h.1 S 1 (fun x hx =>
    covering_through_four B h (insert x S) (by rw [card_insert_of_not_mem hx, hs]))
  rw [hs] at ht
  omega

theorem pair_min (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) : 13 ≤ (through B S).card := by
  have ht := multiplicity_step B h.1 S 4 (fun x hx =>
    triple_min B h (insert x S) (by rw [card_insert_of_not_mem hx, hs]))
  rw [hs] at ht
  omega

theorem point_min (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=1) : 40 ≤ (through B S).card := by
  have ht := multiplicity_step B h.1 S 13 (fun x hx =>
    pair_min B h (insert x S) (by rw [card_insert_of_not_mem hx, hs]))
  rw [hs] at ht
  omega

theorem covering_ge_120 (B : Family b) (h : IsCovering B) : 120 ≤ b := by
  have ht := multiplicity_step B h.1 ∅ 40 (fun x hx =>
    point_min B h (insert x ∅) (by simp))
  simp [through] at ht
  omega

theorem covering_exact_120_if_le (B : Family b) (h : IsCovering B) (hb : b≤120) :
    b=120 := by
  exact le_antisymm hb (covering_ge_120 B h)

#print axioms extension_double_count
#print axioms covering_ge_120
#print axioms covering_exact_120_if_le
end DotLean001
