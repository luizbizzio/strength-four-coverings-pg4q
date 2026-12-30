/-
Author: James Sealtiel. Lean code prepared with Dot. Conditional partition theorem.
No dependency on Cfg, the covering axiom, or the line-deletion impossibility.
Indexed blocks are permitted, including repeated rows before equality is proved.
-/
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LineDeletion.Partition
open Finset
open scoped BigOperators

noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

def n (q : ℕ) : ℤ := (q : ℤ)^2 + q + 1
def k (q : ℕ) : ℤ := q * n q
def r (q : ℕ) : ℤ := k q + 1
def v (q : ℕ) : ℤ := q * k q
def b (q : ℕ) : ℤ := q * r q

def link (B : I → Finset X) (x : X) : Finset I := univ.filter (fun i => x ∈ B i)
def s (B : I → Finset X) (i j : I) : ℤ := ((B i ∩ B j).card : ℤ)
def a (B : I → Finset X) (x y : X) : ℤ := ((link B x ∩ link B y).card : ℤ)
def f (q : ℕ) (B : I → Finset X) (x y : X) : ℤ := a B x y - n q
def d (q : ℕ) (B : I → Finset X) (i j : I) : ℤ := s B i j - n q

def offsum {T : Type*} [Fintype T] [DecidableEq T] (F : T → T → ℤ) : ℤ :=
  ∑ p ∈ (univ : Finset T).offDiag, F p.1 p.2

structure Regular (q : ℕ) (B : I → Finset X) : Prop where
  hq : 3 ≤ q
  points : (Fintype.card X : ℤ) = v q
  blocks : (Fintype.card I : ℤ) = b q
  size : ∀ i, ((B i).card : ℤ) = k q
  replication : ∀ x, ((link B x).card : ℤ) = r q
  excess : ∀ x y, x ≠ y → 0 ≤ f q B x y

/-- Twice each unordered quantity, so signed equality is integral and exact. -/
def signed2 (q : ℕ) (B : I → Finset X) : ℤ :=
  offsum (fun i j => s B i j * (s B i j - 1) * d q B i j)
def M2 (q : ℕ) : ℤ := v q * (v q - 1)
def F2 (q : ℕ) (B : I → Finset X) : ℤ := offsum (f q B)
def coeffB (q : ℕ) : ℤ := -(q : ℤ)^3 - 3 * (q : ℤ)^2
def coeffP (q : ℕ) : ℤ := 2*(q : ℤ)^4 + 2*(q : ℤ)^3 + 3*(q : ℤ)^2 - 2*q - 1

def G2 (q : ℕ) (B : I → Finset X) : ℤ :=
  offsum (fun x y => f q B x y * (f q B x y - 1))
def R2 (q : ℕ) (B : I → Finset X) : ℤ :=
  offsum (fun i j => s B i j * d q B i j * (d q B i j + 1))

lemma mem_link {B : I → Finset X} {x : X} {i : I} :
    i ∈ link B x ↔ x ∈ B i := by simp [link]
lemma s_comm (B : I → Finset X) (i j : I) : s B i j = s B j i := by
  simp [s, inter_comm]
lemma a_comm (B : I → Finset X) (x y : X) : a B x y = a B y x := by
  simp [a, inter_comm]
lemma s_nonneg (B : I → Finset X) (i j : I) : 0 ≤ s B i j := by
  unfold s; positivity
lemma n_pos (h : 3 ≤ q) : 0 < n q := by unfold n; positivity
lemma n_gt_two (h : 3 ≤ q) : 2 < n q := by
  have hq : (3 : ℤ) ≤ q := by exact_mod_cast h
  unfold n; nlinarith
lemma k_pos (h : 3 ≤ q) : 0 < k q := by
  have hq : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  exact mul_pos hq (n_pos h)
lemma diag_s {q : ℕ} {B : I → Finset X} (h : Regular q B) (i : I) :
    s B i i = k q := by simp [s, h.size]
lemma diag_a {q : ℕ} {B : I → Finset X} (h : Regular q B) (x : X) :
    a B x x = r q := by simp [a, h.replication]

lemma offsum_row {T : Type*} [Fintype T] [DecidableEq T] (F : T → T → ℤ) :
    offsum F = ∑ i, ∑ j ∈ univ.erase i, F i j := by
  unfold offsum
  refine sum_finset_product _ _ _ fun p => ?_
  simp [mem_offDiag, eq_comm]

lemma offsum_full {T : Type*} [Fintype T] [DecidableEq T] (F : T → T → ℤ) :
    (∑ i, ∑ j, F i j) = (∑ i, F i i) + offsum F := by
  rw [offsum_row, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (add_sum_erase _ _ (mem_univ i)).symm

lemma offsum_add {T : Type*} [Fintype T] [DecidableEq T] (F G : T → T → ℤ) :
    offsum (fun i j => F i j + G i j) = offsum F + offsum G := by
  simp [offsum, sum_add_distrib]
lemma offsum_sub {T : Type*} [Fintype T] [DecidableEq T] (F G : T → T → ℤ) :
    offsum (fun i j => F i j - G i j) = offsum F - offsum G := by
  simp [offsum, sum_sub_distrib]
lemma offsum_mul {T : Type*} [Fintype T] [DecidableEq T] (c : ℤ) (F : T → T → ℤ) :
    offsum (fun i j => c * F i j) = c * offsum F := by
  simp [offsum, mul_sum]
lemma offsum_const {T : Type*} [Fintype T] [DecidableEq T] (c : ℤ) :
    offsum (fun (_ _ : T) => c) = (Fintype.card T : ℤ) *
      ((Fintype.card T : ℤ) - 1) * c := by
  unfold offsum
  rw [sum_const, nsmul_eq_mul, offDiag_card, card_univ,
    Nat.cast_sub (Nat.le_mul_self _)]
  push_cast; ring

lemma sum_s {q : ℕ} {B : I → Finset X} (h : Regular q B) (i : I) :
    ∑ j, s B i j = k q * r q := by
  have E : ∀ j, s B i j = ∑ _x ∈ B i ∩ B j, (1 : ℤ) := by
    intro j; simp [s]
  simp_rw [E]
  have hs : (∑ j, ∑ _x ∈ B i ∩ B j, (1 : ℤ)) =
      ∑ x ∈ B i, ∑ _j ∈ link B x, (1 : ℤ) := by
    refine sum_comm' fun j x => ?_
    simp [mem_link, and_comm]
  rw [hs]
  simp_rw [sum_const, nsmul_eq_mul, mul_one, h.replication]
  rw [sum_const, nsmul_eq_mul, h.size]

lemma sum_a {q : ℕ} {B : I → Finset X} (h : Regular q B) (x : X) :
    ∑ y, a B x y = r q * k q := by
  have E : ∀ y, a B x y = ∑ _i ∈ link B x ∩ link B y, (1 : ℤ) := by
    intro y; simp [a]
  simp_rw [E]
  have hs : (∑ y, ∑ _i ∈ link B x ∩ link B y, (1 : ℤ)) =
      ∑ i ∈ link B x, ∑ _y ∈ B i, (1 : ℤ) := by
    refine sum_comm' fun y i => ?_
    simp [mem_link, and_comm]
  rw [hs]
  simp_rw [sum_const, nsmul_eq_mul, mul_one, h.size]
  rw [sum_const, nsmul_eq_mul, h.replication]

/-- Full (including diagonal) square-moment identity by one reindexing of quadruples. -/
lemma full_squares (B : I → Finset X) :
    (∑ i, ∑ j, s B i j ^ 2) = ∑ x, ∑ y, a B x y ^ 2 := by
  suffices H : (∑ p : I×I, s B p.1 p.2^2) = ∑ t : X×X, a B t.1 t.2^2 by
    simpa only [Fintype.sum_prod_type] using H
  have E : ∀ p : I × I, s B p.1 p.2 ^ 2 =
      ∑ _t ∈ (B p.1 ∩ B p.2) ×ˢ (B p.1 ∩ B p.2), (1 : ℤ) := by
    intro p; simp [s, pow_two, card_product]
  have H : ∀ t : X × X, a B t.1 t.2 ^ 2 =
      ∑ _p ∈ (link B t.1 ∩ link B t.2) ×ˢ
              (link B t.1 ∩ link B t.2), (1 : ℤ) := by
    intro t; simp [a, pow_two, card_product]
  simp_rw [E, H]
  refine sum_comm' fun p t => ?_
  simp only [mem_univ, true_and, mem_product, mem_inter, mem_link]
  tauto

lemma row_d {q : ℕ} {B : I → Finset X} (h : Regular q B) (i : I) :
    ∑ j ∈ univ.erase i, d q B i j = -( (q : ℤ)^3 - 1) := by
  have h1 := add_sum_erase (univ : Finset I) (fun j => s B i j) (mem_univ i)
  rw [(sum_s h) i, (diag_s h) i] at h1
  have h2 := card_erase_add_one (mem_univ i)
  rw [card_univ] at h2
  have h3 : ((univ.erase i : Finset I).card : ℤ) = b q - 1 := by
    have hh : ((univ.erase i : Finset I).card : ℤ) + 1 = (Fintype.card I : ℤ) := by exact_mod_cast h2
    rw [h.blocks] at hh; linarith
  unfold d
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h3]
  have E : k q * r q - k q - (b q - 1)*n q = -((q : ℤ)^3 - 1) := by
    unfold b r k n; ring
  linarith

lemma row_f {q : ℕ} {B : I → Finset X} (h : Regular q B) (x : X) :
    ∑ y ∈ univ.erase x, f q B x y = n q - 1 := by
  have h1 := add_sum_erase (univ : Finset X) (fun y => a B x y) (mem_univ x)
  rw [(sum_a h) x, (diag_a h) x] at h1
  have h2 := card_erase_add_one (mem_univ x)
  rw [card_univ] at h2
  have h3 : ((univ.erase x : Finset X).card : ℤ) = v q - 1 := by
    have hh : ((univ.erase x : Finset X).card : ℤ) + 1 = (Fintype.card X : ℤ) := by exact_mod_cast h2
    rw [h.points] at hh; linarith
  unfold f
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h3]
  have E : r q * k q - r q - (v q - 1)*n q = n q - 1 := by
    unfold v r k n; ring
  linarith

lemma F2_eq {q : ℕ} {B : I → Finset X} (h : Regular q B) :
    F2 q B = v q * (n q - 1) := by
  rw [F2, offsum_row]
  simp_rw [(row_f h)]
  rw [sum_const, nsmul_eq_mul, card_univ, h.points]

lemma D1_eq {q : ℕ} {B : I → Finset X} (h : Regular q B) :
    offsum (d q B) = -b q * ((q : ℤ)^3 - 1) := by
  rw [offsum_row]
  simp_rw [(row_d h)]
  rw [sum_const, nsmul_eq_mul, card_univ, h.blocks]
  ring

lemma square_expand {T : Type*} [Fintype T] [DecidableEq T]
    (C : ℤ) (A : T → T → ℤ) :
    offsum (fun i j => (C + A i j)^2) =
      (Fintype.card T : ℤ) * ((Fintype.card T : ℤ)-1) * C^2 +
      2*C*offsum A + offsum (fun i j => A i j^2) := by
  have E : (fun i j => (C + A i j)^2) =
      (fun i j => (C^2 + (2*C)*A i j) + A i j^2) := by
    funext i j; ring
  rw [E, offsum_add, offsum_add, offsum_const, offsum_mul]

lemma second_moment {q : ℕ} {B : I → Finset X} (h : Regular q B) :
    offsum (fun i j => d q B i j ^ 2) -
      offsum (fun x y => f q B x y ^ 2) =
        (q : ℤ)*(q+1)*n q*((q : ℤ)^3-(q : ℤ)^2-1) := by
  have H := full_squares B
  rw [offsum_full (fun i j => s B i j ^ 2),
      offsum_full (fun x y => a B x y ^ 2)] at H
  simp_rw [(diag_s h), (diag_a h), sum_const, nsmul_eq_mul, card_univ] at H
  rw [h.blocks,h.points] at H
  have hs : (fun i j => s B i j ^ 2) = (fun i j => (n q+d q B i j)^2) := by
    funext i j; unfold d; ring
  have ha : (fun x y => a B x y ^ 2) = (fun x y => (n q+f q B x y)^2) := by
    funext x y; unfold f; ring
  rw [hs, ha, square_expand, square_expand, h.blocks, h.points, (D1_eq h), ← F2, (F2_eq h)] at H
  have E : v q * r q^2 + v q*(v q-1)*n q^2 + 2*n q*(v q*(n q-1))
      - (b q*k q^2+b q*(b q-1)*n q^2+2*n q*(-b q*((q:ℤ)^3-1))) =
       (q : ℤ)*(q+1)*n q*((q : ℤ)^3-(q : ℤ)^2-1) := by
    unfold v b r k n; ring
  linarith

lemma D2_eq {q : ℕ} {B : I → Finset X} (h : Regular q B) :
    offsum (fun i j => d q B i j ^ 2) =
      (q:ℤ)*((q:ℤ)^2-1)*n q^2 + G2 q B := by
  have E : (fun x y => f q B x y * (f q B x y-1)) =
      (fun x y => f q B x y^2 - f q B x y) := by funext x y; ring
  have H := (second_moment h)
  rw [G2,E,offsum_sub,← F2,(F2_eq h)]
  have E' : v q*(n q-1) + (q:ℤ)*(q+1)*n q*((q:ℤ)^3-(q:ℤ)^2-1) =
      (q:ℤ)*((q:ℤ)^2-1)*n q^2 := by unfold v k n; ring
  linarith

lemma signed_remainder {q : ℕ} {B : I → Finset X} (h : Regular q B) :
    signed2 q B = coeffB q * M2 q + coeffP q * F2 q B +
      (n q-2)*G2 q B + R2 q B := by
  have E : (fun i j => s B i j * (s B i j-1)*d q B i j) =
      (fun i j => (n q-2)*(n q*d q B i j + d q B i j^2) +
        s B i j*d q B i j*(d q B i j+1)) := by
    funext i j; unfold d; ring
  rw [signed2,E,offsum_add,offsum_mul,offsum_add,offsum_mul,
      (D1_eq h),(D2_eq h),← R2, (F2_eq h)]
  unfold M2 coeffB coeffP v b r k n
  ring

lemma int_adj_nonneg (z : ℤ) : 0 ≤ z*(z+1) := by
  by_cases h : 0 ≤ z
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma int_prev_nonneg (z : ℤ) : 0 ≤ z*(z-1) := by
  by_cases h : 1 ≤ z
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma G2_nonneg (q : ℕ) (B : I → Finset X) : 0 ≤ G2 q B := by
  unfold G2 offsum
  exact sum_nonneg fun p _ => int_prev_nonneg _

lemma R2_nonneg (q : ℕ) (B : I → Finset X) : 0 ≤ R2 q B := by
  unfold R2 offsum
  exact sum_nonneg fun p _ => by
    change 0 ≤ s B p.1 p.2*d q B p.1 p.2*(d q B p.1 p.2+1)
    rw [mul_assoc]; exact mul_nonneg (s_nonneg _ _ _) (int_adj_nonneg _)

lemma remainders_zero {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) :
      G2 q B = 0 ∧ R2 q B = 0 := by
  have H := (signed_remainder h)
  rw [he] at H
  have hn : 0 < n q-2 := by have := n_gt_two h.hq; omega
  have hG := G2_nonneg q B
  have hR := R2_nonneg q B
  have hGN := mul_nonneg (le_of_lt hn) hG
  have z : (n q-2)*G2 q B = 0 := by linarith
  have hG0 := (mul_eq_zero.mp z).resolve_left (ne_of_gt hn)
  exact ⟨hG0, by linarith⟩

lemma excess_binary {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) (x y : X) (hxy : x ≠ y) :
    f q B x y = 0 ∨ f q B x y = 1 := by
  have H := ((remainders_zero h) he).1
  unfold G2 offsum at H
  have H' := (sum_eq_zero_iff_of_nonneg fun (p : X×X) (_ : p ∈ (univ : Finset X).offDiag) =>
    int_prev_nonneg (f q B p.1 p.2)).1 H (x,y) (by simp [hxy])
  rcases mul_eq_zero.mp H' with h0|h1
  · exact Or.inl h0
  · change f q B x y - 1 = 0 at h1
    exact Or.inr (by omega)

lemma block_trichotomy {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) (i j : I) (hij : i ≠ j) :
    s B i j = 0 ∨ s B i j = n q-1 ∨ s B i j = n q := by
  have H := ((remainders_zero h) he).2
  unfold R2 offsum at H
  have H' := (sum_eq_zero_iff_of_nonneg fun (p : I×I) (_ : p ∈ (univ : Finset I).offDiag) =>
    show 0 ≤ s B p.1 p.2*d q B p.1 p.2*(d q B p.1 p.2+1) by
      rw [mul_assoc]; exact mul_nonneg (s_nonneg _ _ _) (int_adj_nonneg _)).1 H (i,j) (by simp [hij])
  rcases mul_eq_zero.mp H' with hh|hh
  · rcases mul_eq_zero.mp hh with hs|hd
    · exact Or.inl hs
    · change d q B i j = 0 at hd
      exact Or.inr (Or.inr (by unfold d at hd; omega))
  · change d q B i j + 1 = 0 at hh
    exact Or.inr (Or.inl (by unfold d at hh; omega))

def disjointPairs (B : I → Finset X) : Finset (I×I) :=
  (univ : Finset I).offDiag.filter (fun p => s B p.1 p.2 = 0)

lemma mem_disjointPairs {B : I → Finset X} {i j : I} :
    (i,j) ∈ disjointPairs B ↔ i ≠ j ∧ s B i j = 0 := by simp [disjointPairs]

lemma disjoint_count {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) :
    ((disjointPairs B).card : ℤ) = (q:ℤ)*(q-1) := by
  have H : offsum (fun i j => d q B i j^2 + d q B i j) =
      ((disjointPairs B).card : ℤ) * (n q*(n q-1)) := by
    unfold offsum
    have E : ∀ p ∈ (univ : Finset I).offDiag,
      d q B p.1 p.2^2+d q B p.1 p.2 =
        if s B p.1 p.2 = 0 then n q*(n q-1) else 0 := by
      intro p hp
      have hp' : p.1 ≠ p.2 := by simpa using hp
      rcases (block_trichotomy h) he p.1 p.2 hp' with hs|hs|hs
      · simp [d,hs]; ring
      · have hn := n_gt_two h.hq
        have hne : s B p.1 p.2 ≠ 0 := by omega
        rw [if_neg hne,d,hs]; ring
      · have hn := n_pos h.hq
        have hne : s B p.1 p.2 ≠ 0 := by omega
        rw [if_neg hne,d,hs]; ring
    rw [sum_congr rfl E, ← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [offsum_add,(D1_eq h),(D2_eq h),((remainders_zero h) he).1,add_zero] at H
  have E : (q:ℤ)*((q:ℤ)^2-1)*n q^2 + -b q*((q:ℤ)^3-1)=
    ((q:ℤ)*(q-1))*(n q*(n q-1)) := by unfold b r k n; ring
  rw [E] at H
  have hn := n_gt_two h.hq
  exact mul_right_cancel₀ (ne_of_gt (mul_pos (by omega) (by omega) : 0 < n q*(n q-1))) H.symm


lemma s_le_n {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) {i j : I} (hij : i ≠ j) :
    s B i j ≤ n q := by
  have hn := n_gt_two h.hq
  rcases block_trichotomy h he i j hij with hs|hs|hs <;> omega

lemma s_eq_zero_iff {B : I → Finset X} {i j : I} :
    s B i j = 0 ↔ Disjoint (B i) (B j) := by
  rw [s, Nat.cast_eq_zero, card_eq_zero, ← disjoint_iff_inter_eq_empty]

/-- Count all incidences between a fixed block and blocks through a fixed point. -/
lemma sum_link_s (B : I → Finset X) (i : I) (x : X) :
    ∑ j ∈ link B x, s B i j = ∑ y ∈ B i, a B x y := by
  have E : ∀ j, s B i j = ∑ _y ∈ B i ∩ B j, (1 : ℤ) := by
    intro j; simp [s]
  have H : ∀ y, a B x y = ∑ _j ∈ link B x ∩ link B y, (1 : ℤ) := by
    intro y; simp [a]
  simp_rw [E,H]
  refine sum_comm' fun j y => ?_
  simp only [mem_link,mem_inter]; tauto

lemma sum_link_d {q : ℕ} {B : I → Finset X} (h : Regular q B) (i : I) (x : X) :
    ∑ j ∈ link B x, d q B i j = -n q + ∑ y ∈ B i, f q B x y := by
  unfold d f
  rw [sum_sub_distrib, sum_sub_distrib, sum_link_s, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, h.replication, h.size]
  unfold r; ring

/-- The key local rigidity step, derived solely from incidence and signed equality. -/
lemma disjoint_local {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B)
    {i j : I} (hij : s B i j = 0) (x : X) (hx : x ∈ B j) :
    (∀ y ∈ B i, f q B x y = 0) ∧
    (∀ l : I, l ≠ j → x ∈ B l → s B i l = n q) := by
  have hxnot : x ∉ B i := fun hx' => (Finset.disjoint_left.1 (s_eq_zero_iff.1 hij)) hx' hx
  have hj : j ∈ link B x := mem_link.2 hx
  have hrest : ∀ l ∈ (link B x).erase j, d q B i l ≤ 0 := by
    intro l hl
    have hxl : x ∈ B l := mem_link.1 (mem_erase.1 hl).2
    have hil : i ≠ l := by intro hh; exact hxnot (hh.symm ▸ hxl)
    unfold d
    have := s_le_n h he hil
    omega
  have hf : ∀ y ∈ B i, 0 ≤ f q B x y := by
    intro y hy
    exact h.excess x y (by intro e; exact hxnot (e.symm ▸ hy))
  have H := add_sum_erase (link B x) (fun l => d q B i l) hj
  rw [sum_link_d h, show d q B i j = -n q by simp [d,hij]] at H
  have H1 := sum_nonpos hrest
  have H2 := sum_nonneg hf
  have H3 : (∑ l ∈ (link B x).erase j, d q B i l) = 0 := by linarith
  have H4 : (∑ y ∈ B i, f q B x y) = 0 := by linarith
  refine ⟨(sum_eq_zero_iff_of_nonneg hf).1 H4, ?_⟩
  intro l hl hxl
  have hl' : l ∈ (link B x).erase j := mem_erase.2 ⟨hl,mem_link.2 hxl⟩
  have hneg : ∑ t ∈ (link B x).erase j, -d q B i t = 0 := by rw [sum_neg_distrib,H3,neg_zero]
  have hd := (sum_eq_zero_iff_of_nonneg fun t ht => neg_nonneg.mpr (hrest t ht)).1 hneg l hl'
  unfold d at hd
  omega

def bad (q : ℕ) (B : I → Finset X) (i : I) : Finset I :=
    (univ.erase i).filter (fun j => s B i j < n q)

def zeros (B : I → Finset X) (i : I) : Finset I :=
    (univ.erase i).filter (fun j => s B i j = 0)

lemma mem_bad {q : ℕ} {B : I → Finset X} {i j : I} :
    j ∈ bad q B i ↔ j ≠ i ∧ s B i j < n q := by simp [bad]
lemma mem_zeros {B : I → Finset X} {i j : I} :
    j ∈ zeros B i ↔ j ≠ i ∧ s B i j = 0 := by simp [zeros]

lemma deficit_sum {q : ℕ} {B : I → Finset X} (h : Regular q B) (i : I) :
    ∑ j ∈ univ.erase i, (n q-s B i j) = ((q:ℤ)-1)*n q := by
  have H := row_d h i
  have E : (fun j => n q-s B i j) = (fun j => -d q B i j) := by
    funext j; unfold d; ring
  rw [E,sum_neg_distrib,H]
  unfold n; ring

lemma zeros_card_le {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) (i : I) :
    ((zeros B i).card : ℤ) ≤ (q:ℤ)-1 := by
  have hs := deficit_sum h i
  have hsub : zeros B i ⊆ univ.erase i := filter_subset _ _
  have hn : 0 < n q := n_pos h.hq
  have h1 : ∑ j ∈ zeros B i, (n q-s B i j) =
      ((zeros B i).card : ℤ)*n q := by
    rw [sum_congr rfl fun j hj => show n q-s B i j = n q by rw [(mem_zeros.1 hj).2,sub_zero],sum_const,nsmul_eq_mul]
  have h2 : (∑ j ∈ zeros B i, (n q-s B i j)) ≤ (∑ j ∈ (univ : Finset I).erase i, (n q-s B i j)) := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro j hj _
    have hj' := (mem_erase.1 hj).1
    have := s_le_n h he hj'.symm
    omega
  rw [h1,hs] at h2
  exact le_of_mul_le_mul_right h2 hn

lemma bad_deficit {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) (i : I) :
    ∑ j ∈ bad q B i, (n q-s B i j) = ((q:ℤ)-1)*n q := by
  unfold bad
  rw [sum_filter]
  have E : ∀ j ∈ (univ : Finset I).erase i,
      (if s B i j < n q then n q-s B i j else 0) = n q-s B i j := by
    intro j hj
    have hn := s_le_n h he (mem_erase.1 hj).1.symm
    split_ifs <;> omega
  rw [sum_congr rfl E,deficit_sum h i]

lemma bad_card_ge {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) (i : I) :
    (q:ℤ)-1 ≤ ((bad q B i).card : ℤ) := by
  have H : ∑ j ∈ bad q B i, (n q-s B i j) ≤ ∑ _j ∈ bad q B i, n q :=
    sum_le_sum fun j _ => by have := s_nonneg B i j; omega
  rw [bad_deficit h he i,sum_const,nsmul_eq_mul] at H
  exact le_of_mul_le_mul_right H (n_pos h.hq)

/-- All negative intersections in a row containing a zero are zero intersections. -/
lemma bad_all_zero {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B)
    {i j : I} (hj : j ∈ zeros B i) :
    ((bad q B i).card : ℤ) = (q:ℤ)-1 ∧
      ∀ l ∈ bad q B i, s B i l = 0 := by
  have hij := (mem_zeros.1 hj).2
  have hji := (mem_zeros.1 hj).1
  have hn := n_pos h.hq
  have hjbad : j ∈ bad q B i := mem_bad.2 ⟨hji,by rw [hij]; exact hn⟩
  have hsub : insert i ((bad q B i).erase j) ⊆ zeros B j := by
    intro l hl
    rcases mem_insert.1 hl with rfl|hl
    · exact mem_zeros.2 ⟨hji.symm, by rw [s_comm]; exact hij⟩
    · have hl' := mem_erase.1 hl
      have hbad := (mem_bad.1 hl'.2).2
      refine mem_zeros.2 ⟨hl'.1, s_eq_zero_iff.2 ?_⟩
      rw [disjoint_left]
      intro x hxj hxl
      have H := (disjoint_local h he hij x hxj).2 l hl'.1 hxl
      exact (ne_of_lt hbad) H
  have hinot : i ∉ (bad q B i).erase j := by
    intro hi; exact (mem_bad.1 (mem_erase.1 hi).2).1 rfl
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hinot, card_erase_of_mem hjbad, Nat.sub_add_cancel (card_pos.2 ⟨j,hjbad⟩)] at hcard
  have hle : ((bad q B i).card : ℤ) ≤ (q:ℤ)-1 :=
    le_trans (by exact_mod_cast hcard) (zeros_card_le h he j)
  have hc := le_antisymm hle (bad_card_ge h he i)
  refine ⟨hc,?_⟩
  have H := bad_deficit h he i
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at H
  have H0 : ∑ l ∈ bad q B i, s B i l = 0 := by linarith
  exact (sum_eq_zero_iff_of_nonneg fun l _ => s_nonneg B i l).1 H0

lemma bad_eq_zeros {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B)
    {i j : I} (hj : j ∈ zeros B i) :
    bad q B i = zeros B i := by
  ext l
  constructor
  · intro hl; exact mem_zeros.2 ⟨(mem_bad.1 hl).1,(bad_all_zero h he hj).2 l hl⟩
  · intro hl; exact mem_bad.2 ⟨(mem_zeros.1 hl).1,by rw [(mem_zeros.1 hl).2]; exact n_pos h.hq⟩


def IsPartition (q : ℕ) (B : I → Finset X) (T : Finset I) : Prop :=
    T.card = q ∧
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (B i) (B j)) ∧
    T.biUnion B = univ

lemma exists_disjoint_pair {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) :
    ∃ i j, j ∈ zeros B i := by
  have H := disjoint_count h he
  have hq : (3:ℤ) ≤ q := by exact_mod_cast h.hq
  have Hpos : 0 < ((disjointPairs B).card : ℤ) := by
    rw [H]; exact mul_pos (by omega) (by omega)
  have hc : 0 < (disjointPairs B).card := by exact_mod_cast Hpos
  obtain ⟨⟨i,j⟩,hp⟩ := card_pos.1 hc
  have hp' := mem_disjointPairs.1 hp
  exact ⟨i,j,mem_zeros.2 ⟨hp'.1.symm,hp'.2⟩⟩

/-- All seven conclusions follow under signed equality; the partition is built from one zero. -/
theorem conditional_partition {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) :
    (∀ x y : X, x ≠ y → f q B x y = 0 ∨ f q B x y = 1) ∧
    (∀ i j : I, i ≠ j → s B i j = 0 ∨ s B i j = n q-1 ∨ s B i j = n q) ∧
    ((disjointPairs B).card : ℤ) = (q:ℤ)*(q-1) ∧
    ∃ T : Finset I, IsPartition q B T ∧
      disjointPairs B = T.offDiag ∧
      (∀ i ∈ T, ∀ j ∉ T, s B i j = n q) ∧
      (∀ x y : X, x ≠ y → 0 < f q B x y → ∃ i ∈ T, x ∈ B i ∧ y ∈ B i) := by
  refine ⟨excess_binary h he,block_trichotomy h he,disjoint_count h he,?_⟩
  obtain ⟨i,j,hj⟩ := exists_disjoint_pair h he
  have hij := (mem_zeros.1 hj).2
  let T := insert i (zeros B i)
  have hiT : i ∈ T := mem_insert_self _ _
  have hjT : j ∈ T := mem_insert_of_mem hj
  have hcardz : ((zeros B i).card : ℤ) = (q:ℤ)-1 := by
    rw [← bad_eq_zeros h he hj]; exact (bad_all_zero h he hj).1
  have hnot : i ∉ zeros B i := by intro hh; exact (mem_zeros.1 hh).1 rfl
  have hcT : T.card = q := by
    have hCT : (T.card : ℤ) = q := by
      dsimp [T]; rw [card_insert_of_notMem hnot,Nat.cast_add,Nat.cast_one,hcardz]; ring
    exact_mod_cast hCT
  have hpw : ∀ l ∈ T, ∀ m ∈ T, l ≠ m → Disjoint (B l) (B m) := by
    intro l hl m hm hlm
    have hl' := mem_insert.1 hl
    have hm' := mem_insert.1 hm
    rcases hl' with rfl|hl'
    · rcases hm' with rfl|hm'
      · exact (hlm rfl).elim
      · exact s_eq_zero_iff.1 (mem_zeros.1 hm').2
    · rcases hm' with rfl|hm'
      · exact (s_eq_zero_iff.1 (mem_zeros.1 hl').2).symm
      · rw [disjoint_left]
        intro x hxl hxm
        have H := (disjoint_local h he (mem_zeros.1 hl').2 x hxl).2 m hlm.symm hxm
        rw [(mem_zeros.1 hm').2] at H
        exact (ne_of_gt (n_pos h.hq)) H.symm
  have hcov : T.biUnion B = univ := by
    have hc : ((T.biUnion B).card : ℤ) = v q := by
      rw [card_biUnion (fun l hl m hm hlm => hpw l hl m hm hlm),Nat.cast_sum]
      simp_rw [h.size]
      rw [sum_const,nsmul_eq_mul,hcT]
      rfl
    have hc' : (T.biUnion B).card = Fintype.card X := by
      rw [← h.points] at hc; exact_mod_cast hc
    exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,hc'])
  have hpd : T.offDiag ⊆ disjointPairs B := by
    intro p hp
    have hp' := mem_offDiag.1 hp
    exact mem_disjointPairs.2 ⟨hp'.2.2,s_eq_zero_iff.2 (hpw p.1 hp'.1 p.2 hp'.2.1 hp'.2.2)⟩
  have hpdcard : T.offDiag.card = (disjointPairs B).card := by
    have H : (T.offDiag.card : ℤ) = ((disjointPairs B).card : ℤ) := by
      rw [offDiag_card,hcT,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul,disjoint_count h he]
      ring
    exact_mod_cast H
  have hpairs : disjointPairs B = T.offDiag :=
    (eq_of_subset_of_card_le hpd (by rw [hpdcard])).symm
  have htrans : ∀ l ∈ T, ∀ m ∉ T, s B l m = n q := by
    intro l hl m hm
    have hlm : l ≠ m := by intro E; exact hm (E ▸ hl)
    have hlz : ∃ t, t ∈ zeros B l := by
      by_cases H : l = i
      · subst l; exact ⟨j,hj⟩
      · exact ⟨i,mem_zeros.2 ⟨Ne.symm H,s_eq_zero_iff.2 (hpw l hl i hiT H)⟩⟩
    obtain ⟨t,ht⟩ := hlz
    rcases block_trichotomy h he l m hlm with H|H|H
    · have Hmem : (l,m) ∈ disjointPairs B := mem_disjointPairs.2 ⟨hlm,H⟩
      rw [hpairs] at Hmem
      exact (hm (mem_offDiag.1 Hmem).2.1).elim
    · have Hbad : m ∈ bad q B l := mem_bad.2 ⟨hlm.symm,by omega⟩
      have Hz := (bad_all_zero h he ht).2 m Hbad
      have Hn := n_gt_two h.hq
      omega
    · exact H
  have hpositive : ∀ x y : X, x ≠ y → 0 < f q B x y →
      ∃ l ∈ T, x ∈ B l ∧ y ∈ B l := by
    intro x y _ hf
    have hx : x ∈ T.biUnion B := by rw [hcov]; simp
    obtain ⟨l,hl,hxl⟩ := mem_biUnion.1 hx
    by_cases hyl : y ∈ B l
    · exact ⟨l,hl,hxl,hyl⟩
    · have hy : y ∈ T.biUnion B := by rw [hcov]; simp
      obtain ⟨m,hm,hym⟩ := mem_biUnion.1 hy
      have hml : m ≠ l := by intro E; exact hyl (E ▸ hym)
      have h0 := (disjoint_local h he (s_eq_zero_iff.2 (hpw m hm l hl hml)) x hxl).1 y hym
      omega
  exact ⟨T,⟨hcT,hpw,hcov⟩,hpairs,htrans,hpositive⟩

/-- Unordered count, expressed as twice the number to avoid division and
    relying on the actual off-diagonal indexed pairs rather than labeled block sets. -/
theorem unordered_disjoint_count {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) :
    (disjointPairs B).card = 2 * q.choose 2 := by
  have H := disjoint_count h he
  have hq1 : 1 ≤ q := by have := h.hq; omega
  have Hcast : ((q*(q-1):ℕ):ℤ) = (q:ℤ)*(q-1) := by
    push_cast [Nat.cast_sub hq1]
    rfl
  rw [← Hcast] at H
  have E : (disjointPairs B).card = q*(q-1) := by exact_mod_cast H
  rw [E,Nat.choose_two_right]
  have hp : q*(q-1)%2=0 := by
    rw [Nat.mul_mod]
    by_cases hh : q%2=0
    · simp [hh]
    · have hh' : (q-1)%2=0 := by omega
      simp [hh']
  omega

/-- Twice the original signed count, computed on ordered point pairs;
the block pairs in each link remain ordered, exactly as in the note. -/
def pointSigned2 (q : ℕ) (B : I → Finset X) : ℤ :=
  ∑ p ∈ (univ : Finset X).offDiag,
    ∑ u ∈ (link B p.1 ∩ link B p.2).offDiag, d q B u.1 u.2

theorem signed2_as_points (q : ℕ) (B : I → Finset X) :
    signed2 q B = pointSigned2 q B := by
  have E : ∀ u : I×I, s B u.1 u.2 * (s B u.1 u.2 - 1) * d q B u.1 u.2 =
      ∑ _p ∈ (B u.1 ∩ B u.2).offDiag, d q B u.1 u.2 := by
    intro u
    rw [sum_const,nsmul_eq_mul,offDiag_card,Nat.cast_sub (Nat.le_mul_self _)]
    unfold s; push_cast; ring
  unfold signed2 offsum pointSigned2
  simp_rw [E]
  refine sum_comm' fun u p => ?_
  simp only [mem_offDiag,mem_inter,mem_univ,true_and,mem_link]
  tauto

/-- Indexed ordered pairs of distinct blocks meeting in exactly t points. -/
def pairsAt (B : I → Finset X) (t : ℤ) : Finset (I×I) :=
  (univ : Finset I).offDiag.filter (fun p => s B p.1 p.2 = t)

lemma pairsAt_zero (B : I → Finset X) : pairsAt B 0 = disjointPairs B := rfl

/-- q=3 exact intersection distribution, in ordered-pair convention. -/
theorem q3_intersection_counts {B : I → Finset X} (h : Regular 3 B)
    (he : signed2 3 B = coeffB 3 * M2 3 + coeffP 3 * F2 3 B) :
    (pairsAt B 0).card = 6 ∧
    (pairsAt B 12).card = 3042 ∧ (pairsAt B 13).card = 11232 := by
  have hz : ((pairsAt B 0).card : ℤ) = 6 := by
    rw [pairsAt_zero,disjoint_count h he]; norm_num
  have H := D1_eq h
  norm_num [b,r,k,n] at H
  have E : ∀ p ∈ (univ : Finset I).offDiag, d 3 B p.1 p.2 =
      (if s B p.1 p.2 = 0 then (-13:ℤ) else 0) +
      (if s B p.1 p.2 = 12 then (-1:ℤ) else 0) := by
    intro p hp
    have hp' : p.1 ≠ p.2 := by simpa using hp
    have ht := block_trichotomy h he p.1 p.2 hp'
    norm_num [n] at ht
    rcases ht with H0|H12|H13
    · norm_num [d,n,H0]
    · norm_num [d,n,H12]
    · norm_num [d,n,H13]
  unfold offsum at H
  rw [sum_congr rfl E,sum_add_distrib,← sum_filter,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at H
  change ((pairsAt B 0).card : ℤ)*(-13) + ((pairsAt B 12).card : ℤ)*(-1) = _ at H
  rw [hz] at H
  have h12 : ((pairsAt B 12).card : ℤ) = 3042 := by omega
  have HC : ∑ p ∈ (univ : Finset I).offDiag, (1:ℤ) =
      ((pairsAt B 0).card : ℤ) + ((pairsAt B 12).card : ℤ) + ((pairsAt B 13).card : ℤ) := by
    have E1 : ∀ p ∈ (univ : Finset I).offDiag,
        (1:ℤ) = ((if s B p.1 p.2=0 then 1 else 0)+(if s B p.1 p.2=12 then 1 else 0))+
          (if s B p.1 p.2=13 then 1 else 0) := by
      intro p hp
      have hp' : p.1 ≠ p.2 := by simpa using hp
      have ht := block_trichotomy h he p.1 p.2 hp'
      norm_num [n] at ht
      rcases ht with h0|h1|h2
      · norm_num [h0]
      · norm_num [h1]
      · norm_num [h2]
    rw [sum_congr rfl E1,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter]
    simp [pairsAt]
  have hb := h.blocks
  norm_num [b,r,k,n] at hb
  rw [sum_const,nsmul_eq_mul,mul_one,offDiag_card,card_univ,Nat.cast_sub (Nat.le_mul_self _),
      Nat.cast_mul,hb,hz,h12] at HC
  have h13 : ((pairsAt B 13).card : ℤ) = 11232 := by omega
  exact ⟨by exact_mod_cast hz,by exact_mod_cast h12,by exact_mod_cast h13⟩

/-- One representative per unordered block pair, using the arbitrary finite
enumeration solely to select one of the two orientations. No order hypothesis
on the incidence structure. -/
def unorderedPairsAt (B : I → Finset X) (t : ℤ) : Finset (I×I) :=
    (pairsAt B t).filter (fun p => Fintype.equivFin I p.1 < Fintype.equivFin I p.2)

lemma mem_pairsAt {B : I → Finset X} {p : I×I} {t : ℤ} :
    p ∈ pairsAt B t ↔ p.1 ≠ p.2 ∧ s B p.1 p.2 = t := by simp [pairsAt]

lemma pairsAt_swap {B : I → Finset X} {p : I×I} {t : ℤ}
    (hp : p ∈ pairsAt B t) : p.swap ∈ pairsAt B t := by
  obtain ⟨hn,hs⟩ := mem_pairsAt.1 hp
  apply mem_pairsAt.2
  exact ⟨Ne.symm hn, by simpa [Prod.swap, s_comm B p.2 p.1] using hs⟩

theorem ordered_twice_unordered (B : I → Finset X) (t : ℤ) :
    (pairsAt B t).card = 2 * (unorderedPairsAt B t).card := by
  let e := Fintype.equivFin I
  let L := unorderedPairsAt B t
  let R := (pairsAt B t).filter (fun p => ¬ e p.1 < e p.2)
  have hbij : L.card = R.card := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      change p ∈ (pairsAt B t).filter (fun p => e p.1 < e p.2) at hp
      obtain ⟨hp,hlt⟩ := mem_filter.1 hp
      apply mem_filter.2
      exact ⟨pairsAt_swap hp,not_lt_of_ge (le_of_lt hlt)⟩
    · intro a _ b _ H
      simpa using congrArg Prod.swap H
    · intro p hp
      obtain ⟨hp,hng⟩ := mem_filter.1 hp
      have hne : e p.1 ≠ e p.2 := fun h => (mem_pairsAt.1 hp).1 (e.injective h)
      have hlt : e p.2 < e p.1 := lt_of_le_of_ne (le_of_not_gt hng) (Ne.symm hne)
      refine ⟨p.swap,?_ ,by simp⟩
      apply mem_filter.2
      exact ⟨pairsAt_swap hp,hlt⟩
  have hU : L ∪ R = pairsAt B t := by
    ext p
    change p ∈ ((pairsAt B t).filter (fun p => e p.1 < e p.2)) ∪
      ((pairsAt B t).filter (fun p => ¬ e p.1 < e p.2)) ↔ p ∈ pairsAt B t
    simp only [mem_union,mem_filter]; tauto
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro p hp hn
    exact (mem_filter.1 hn).2 (mem_filter.1 hp).2
  have hc := card_union_of_disjoint hd
  rw [hU, hbij] at hc
  change (pairsAt B t).card = 2 * L.card
  omega

theorem actual_unordered_disjoint_count {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B) :
    (unorderedPairsAt B 0).card = q.choose 2 := by
  have H := ordered_twice_unordered B 0
  rw [pairsAt_zero,unordered_disjoint_count h he] at H
  omega

theorem q3_unordered_intersection_counts {B : I → Finset X} (h : Regular 3 B)
    (he : signed2 3 B = coeffB 3 * M2 3 + coeffP 3 * F2 3 B) :
    (unorderedPairsAt B 0).card = 3 ∧ (unorderedPairsAt B 12).card = 1521 ∧
    (unorderedPairsAt B 13).card = 5616 := by
  obtain ⟨h0,h12,h13⟩ := q3_intersection_counts h he
  have H0 := ordered_twice_unordered B 0
  have H12 := ordered_twice_unordered B 12
  have H13 := ordered_twice_unordered B 13
  omega

/-- Final interface stated in the note's point-side signed-count convention.
The integral equality is the note's equality multiplied by two. -/
theorem partition_from_signed_equality {q : ℕ} {B : I → Finset X} (h : Regular q B)
    (he : pointSigned2 q B = coeffB q * M2 q + coeffP q * F2 q B) :
    (∀ x y : X, x ≠ y → f q B x y = 0 ∨ f q B x y = 1) ∧
    (∀ i j : I, i ≠ j → s B i j = 0 ∨ s B i j = n q-1 ∨ s B i j = n q) ∧
    (unorderedPairsAt B 0).card = q.choose 2 ∧
    ∃ T : Finset I, IsPartition q B T ∧
      disjointPairs B = T.offDiag ∧
      (∀ i ∈ T, ∀ j ∉ T, s B i j = n q) ∧
      (∀ x y : X, x ≠ y → 0 < f q B x y → ∃ i ∈ T, x ∈ B i ∧ y ∈ B i) := by
  have he' : signed2 q B = coeffB q * M2 q + coeffP q * F2 q B := by
    rw [signed2_as_points]; exact he
  obtain ⟨hf,hs,_,hT⟩ := conditional_partition h he'
  exact ⟨hf,hs,actual_unordered_disjoint_count h he',hT⟩

#print axioms conditional_partition
#print axioms unordered_disjoint_count
#print axioms signed2_as_points
#print axioms q3_intersection_counts
#print axioms actual_unordered_disjoint_count
#print axioms q3_unordered_intersection_counts
#print axioms partition_from_signed_equality

end
end LineDeletion.Partition
