import DotLean003.Parameters
namespace DotLean003
open Finset
open scoped BigOperators
open DotLean002

theorem r_pos (q : ℕ) : 0 < r q := by unfold r; omega
theorem v_ge_four {q : ℕ} (hq : 3 ≤ q) : 4 ≤ v q :=
  (k_ge_four hq).trans (k_le_v (by omega))

/-- The strict gaps proving the three Schönheim steps, without division. -/
theorem triple_gap {q : ℕ} (hq : 3 ≤ q) :
    q*(k q-3) < v q-3 := by
  have hk := k_ge_four hq
  have hv := v_ge_four hq
  zify [show 3 ≤ k q by omega, show 3 ≤ v q by omega]
  simp only [v, Nat.cast_mul]
  nlinarith

theorem pair_gap {q : ℕ} (hq : 3 ≤ q) :
    (r q-1)*(k q-2) < (v q-2)*(q+1) := by
  have hk := k_ge_four hq
  have hv := v_ge_four hq
  have hr := r_pos q
  zify [show 1 ≤ r q by omega, show 2 ≤ k q by omega, show 2 ≤ v q by omega]
  push_cast
  simp only [v,k,r,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  nlinarith [sq_nonneg ((q : ℤ)-1)]

theorem point_gap {q : ℕ} (hq : 3 ≤ q) :
    (k q-1)*(k q-1) < (v q-1)*r q := by
  have hk := k_ge_four hq
  have hv := v_ge_four hq
  have hr := r_pos q
  zify [show 1 ≤ k q by omega, show 1 ≤ v q by omega]
  simp only [v,k,r,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  nlinarith [sq_nonneg (q : ℤ)]

theorem triple_min {q b : ℕ} (hq : 3 ≤ q)
    {B : Fin b → Finset (Fin (v q))}
    (h : Covers (v q) (k q) 4 b B)
    (S : Finset (Fin (v q))) (hs : S.card = 3) :
    q+1 ≤ (through B S).card := by
  have ht := multiplicity_step B h.1 S 1 (fun x hx =>
    covering_through h (insert x S) (by rw [card_insert_of_not_mem hx, hs]))
  rw [hs,Nat.mul_one] at ht
  by_contra hn
  have hc : (through B S).card ≤ q := by omega
  exact (not_le_of_gt (triple_gap hq)) (ht.trans (Nat.mul_le_mul_right (k q-3) hc))

theorem pair_min {q b : ℕ} (hq : 3 ≤ q)
    {B : Fin b → Finset (Fin (v q))}
    (h : Covers (v q) (k q) 4 b B)
    (S : Finset (Fin (v q))) (hs : S.card = 2) :
    r q ≤ (through B S).card := by
  have ht := multiplicity_step B h.1 S (q+1) (fun x hx =>
    triple_min hq h (insert x S) (by rw [card_insert_of_not_mem hx,hs]))
  rw [hs] at ht
  by_contra hn
  have hc : (through B S).card ≤ r q-1 := by omega
  exact (not_le_of_gt (pair_gap hq)) (ht.trans (Nat.mul_le_mul_right (k q-2) hc))

theorem point_min {q b : ℕ} (hq : 3 ≤ q)
    {B : Fin b → Finset (Fin (v q))}
    (h : Covers (v q) (k q) 4 b B)
    (S : Finset (Fin (v q))) (hs : S.card = 1) :
    k q ≤ (through B S).card := by
  have ht := multiplicity_step B h.1 S (r q) (fun x hx =>
    pair_min hq h (insert x S) (by rw [card_insert_of_not_mem hx,hs]))
  rw [hs] at ht
  by_contra hn
  have hc : (through B S).card ≤ k q-1 := by omega
  exact (not_le_of_gt (point_gap hq)) (ht.trans (Nat.mul_le_mul_right (k q-1) hc))

theorem covering_ge_v {q b : ℕ} (hq : 3 ≤ q)
    {B : Fin b → Finset (Fin (v q))}
    (h : Covers (v q) (k q) 4 b B) : v q ≤ b := by
  have ht := multiplicity_step B h.1 ∅ (k q)
    (fun x _ => point_min hq h {x} (by simp))
  simp [through] at ht
  exact Nat.le_of_mul_le_mul_right ht (k_pos q)

theorem regular_at_v {q b : ℕ} (hq : 3 ≤ q)
    {B : Fin b → Finset (Fin (v q))}
    (h : Covers (v q) (k q) 4 b B) (hb : b ≤ v q) (x : Fin (v q)) :
    (through B {x}).card = k q := by
  have hb' := le_antisymm hb (covering_ge_v hq h)
  have H : ∀ y : Fin (v q), k q ≤ (through B {y}).card :=
    fun y => point_min hq h {y} (by simp)
  have hs : (∑ y : Fin (v q), (through B {y}).card) = v q*k q := by
    have z := extension_double_count B h.1 ∅
    simpa [through,hb'] using z
  by_contra hn
  have hx : k q < (through B {x}).card := by have := H x; omega
  have hslt : (∑ y : Fin (v q), (k q : ℕ)) <
      ∑ y : Fin (v q), (through B {y}).card :=
    sum_lt_sum (fun y hy => H y) ⟨x,mem_univ x,hx⟩
  simp at hslt
  rw [hs] at hslt
  exact (lt_irrefl _ hslt)

theorem coveringNumber_ge_v {q : ℕ} (hq : 3 ≤ q) :
    v q ≤ coveringNumber (v q) (k q) 4 := by
  have hm : coveringNumber (v q) (k q) 4 ∈
      {b : ℕ | ∃ B : Fin b → Finset (Fin (v q)), Covers (v q) (k q) 4 b B} :=
    Nat.sInf_mem (counts_nonempty hq)
  obtain ⟨B,hB⟩ := hm
  exact covering_ge_v hq hB

theorem lower_from_no_diagonal {q : ℕ} (hq : 3 ≤ q)
    (hno : ∀ B : Fin (v q) → Finset (Fin (v q)),
      Covers (v q) (k q) 4 (v q) B → False) :
    v q+1 ≤ coveringNumber (v q) (k q) 4 := by
  have hm : coveringNumber (v q) (k q) 4 ∈
      {b : ℕ | ∃ B : Fin b → Finset (Fin (v q)), Covers (v q) (k q) 4 b B} :=
    Nat.sInf_mem (counts_nonempty hq)
  obtain ⟨B,hB⟩ := hm
  by_contra hn
  have heq : coveringNumber (v q) (k q) 4 = v q := by
    have := covering_ge_v hq hB
    omega
  revert B hB
  rw [heq]
  exact hno

#print axioms triple_min
#print axioms pair_min
#print axioms point_min
#print axioms regular_at_v
#print axioms lower_from_no_diagonal
end DotLean003
