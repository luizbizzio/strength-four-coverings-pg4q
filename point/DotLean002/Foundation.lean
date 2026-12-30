import DotLean002.Types
open Finset
open scoped BigOperators
namespace DotLean002

def Covers (v k t b : ℕ) (B : Fin b → Finset (Fin v)) : Prop :=
  (∀ i, (B i).card = k) ∧
  (∀ S : Finset (Fin v), S.card = t → ∃ i, S ⊆ B i)

noncomputable def coveringNumber (v k t : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ B : Fin b → Finset (Fin v), Covers v k t b B}

def through {v b : ℕ} (B : Fin b → Finset (Fin v)) (S : Finset (Fin v)) :
    Finset (Fin b) :=
  univ.filter (fun i => S ⊆ B i)

theorem through_mono {v b : ℕ} (B : Fin b → Finset (Fin v))
    {S T : Finset (Fin v)} (h : S ⊆ T) : through B T ⊆ through B S := by
  intro i hi
  simp only [through, mem_filter, mem_univ, true_and] at hi ⊢
  exact h.trans hi

theorem covering_through {v k t b : ℕ} {B : Fin b → Finset (Fin v)}
    (h : Covers v k t b B) (S : Finset (Fin v)) (hs : S.card = t) :
    1 ≤ (through B S).card := by
  obtain ⟨i, hi⟩ := h.2 S hs
  have hm : i ∈ through B S := by simp [through, hi]
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨i, hm⟩)

theorem extension_double_count {v k b : ℕ}
    (B : Fin b → Finset (Fin v)) (hsize : ∀ i, (B i).card = k)
    (S : Finset (Fin v)) :
    (∑ x ∈ (univ \ S), (through B (insert x S)).card) =
      (through B S).card * (k-S.card) := by
  classical
  calc
    _ = ∑ x ∈ (univ \ S), ∑ i : Fin b, if insert x S ⊆ B i then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      simp [through, ← sum_filter]
    _ = ∑ i : Fin b, ∑ x ∈ (univ \ S), if insert x S ⊆ B i then 1 else 0 := by rw [sum_comm]
    _ = ∑ i : Fin b, if S ⊆ B i then k-S.card else 0 := by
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

theorem multiplicity_step {v k b : ℕ}
    (B : Fin b → Finset (Fin v)) (hsize : ∀ i, (B i).card = k)
    (S : Finset (Fin v)) (m : ℕ)
    (h : ∀ x ∉ S, m ≤ (through B (insert x S)).card) :
    (v-S.card)*m ≤ (through B S).card*(k-S.card) := by
  rw [← extension_double_count B hsize S]
  calc
    _ = ∑ x ∈ (univ \ S), m := by simp [card_sdiff (subset_univ S)]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      exact h x (mem_sdiff.mp hx).2

theorem planeSize_pos (q : ℕ) : 0 < planeSize q := by
  unfold planeSize
  omega

theorem planeSize_ge_three {q : ℕ} (hq : 4 ≤ q) : 3 ≤ planeSize q := by
  unfold planeSize
  omega

theorem qr_minus_two_gt {q : ℕ} (hq : 4 ≤ q) :
    q * (planeSize q - 2) < q * planeSize q - 2 := by
  have hr := planeSize_ge_three hq
  have hr2 : planeSize q - 2 + 2 = planeSize q := by omega
  have hqv : 2 ≤ q * planeSize q := by
    calc
      2 ≤ q * 3 := by omega
      _ ≤ q * planeSize q := Nat.mul_le_mul_left q hr
  have hv : q * planeSize q - 2 + 2 = q * planeSize q := by omega
  have hmul : q * (planeSize q - 2) + q * 2 = q * planeSize q := by
    rw [← Nat.mul_add, hr2]
  omega

theorem q1_times_v1_gt {q : ℕ} (hq : 4 ≤ q) :
    (planeSize q - 1)*(planeSize q - 1) <
      (q * planeSize q - 1) * (q + 1) := by
  have hr := planeSize_ge_three hq
  have hr1 : planeSize q - 1 = q*q+q := by unfold planeSize; omega
  have hqv : 1 ≤ q * planeSize q := by
    calc
      1 ≤ q * 3 := by omega
      _ ≤ q * planeSize q := Nat.mul_le_mul_left q hr
  have hvm := Nat.sub_add_cancel hqv
  have hmul : (q*planeSize q-1)*(q+1) + (q+1) = (q*planeSize q)*(q+1) := by
    calc
      _ = (q*planeSize q-1+1)*(q+1) := by ring
      _ = _ := by rw [hvm]
  have he : (planeSize q-1)*(planeSize q-1) + (q*q+q) =
      (q*planeSize q)*(q+1) := by
    rw [hr1]
    unfold planeSize
    ring
  have hq2 : 1 < q*q := by
    have h := Nat.mul_le_mul_left q (show 2 ≤ q by omega)
    omega
  omega

theorem diagonal_pair_min {q b : ℕ} (hq : 4 ≤ q)
    {B : Fin b → Finset (Fin (q * planeSize q))}
    (h : Covers (q * planeSize q) (planeSize q) 3 b B)
    (S : Finset (Fin (q * planeSize q))) (hs : S.card = 2) :
    q+1 ≤ (through B S).card := by
  have ht := multiplicity_step B h.1 S 1 (fun x hx =>
    covering_through h (insert x S) (by rw [card_insert_of_not_mem hx, hs]))
  rw [hs, Nat.mul_one] at ht
  by_contra hn
  have hc : (through B S).card ≤ q := by omega
  have hmul := Nat.mul_le_mul_right (planeSize q-2) hc
  have hh := qr_minus_two_gt hq
  omega

theorem diagonal_point_min {q b : ℕ} (hq : 4 ≤ q)
    {B : Fin b → Finset (Fin (q * planeSize q))}
    (h : Covers (q * planeSize q) (planeSize q) 3 b B)
    (S : Finset (Fin (q * planeSize q))) (hs : S.card = 1) :
    planeSize q ≤ (through B S).card := by
  have ht := multiplicity_step B h.1 S (q+1) (fun x hx =>
    diagonal_pair_min hq h (insert x S) (by rw [card_insert_of_not_mem hx, hs]))
  rw [hs] at ht
  by_contra hn
  have hc : (through B S).card ≤ planeSize q-1 := by omega
  have hmul := Nat.mul_le_mul_right (planeSize q-1) hc
  have hh := q1_times_v1_gt hq
  omega

theorem covering_ge_qr {q b : ℕ} (hq : 4 ≤ q)
    {B : Fin b → Finset (Fin (q * planeSize q))}
    (h : Covers (q * planeSize q) (planeSize q) 3 b B) :
    q*planeSize q ≤ b := by
  have ht := multiplicity_step B h.1 ∅ (planeSize q)
    (fun x _ => diagonal_point_min hq h {x} (by simp))
  simp [through] at ht
  exact Nat.le_of_mul_le_mul_right ht (planeSize_pos q)

theorem diagonal_point_sum {q b : ℕ}
    {B : Fin b → Finset (Fin (q * planeSize q))}
    (h : Covers (q * planeSize q) (planeSize q) 3 b B) :
    (∑ x : Fin (q*planeSize q), (through B {x}).card) = b * planeSize q := by
  have z := extension_double_count B h.1 ∅
  simpa [through] using z

theorem regular_if_le_qr {q b : ℕ} (hq : 4 ≤ q)
    {B : Fin b → Finset (Fin (q * planeSize q))}
    (h : Covers (q * planeSize q) (planeSize q) 3 b B)
    (hb : b ≤ q*planeSize q) (x : Fin (q*planeSize q)) :
    (through B {x}).card = planeSize q := by
  have hb' := le_antisymm hb (covering_ge_qr hq h)
  have H : ∀ y : Fin (q*planeSize q), planeSize q ≤ (through B {y}).card :=
    fun y => diagonal_point_min hq h {y} (by simp)
  have hs : (∑ y : Fin (q*planeSize q), (through B {y}).card) =
      (q*planeSize q)*planeSize q :=
    (diagonal_point_sum h).trans (congrArg (fun n : ℕ => n * planeSize q) hb')
  by_contra hn
  have hx : planeSize q < (through B {x}).card := by have := H x; omega
  have hslt : (∑ y : Fin (q*planeSize q), (planeSize q : ℕ)) <
      ∑ y : Fin (q*planeSize q), (through B {y}).card :=
    sum_lt_sum (fun y hy => H y) ⟨x, mem_univ x, hx⟩
  simp at hslt
  rw [hs] at hslt
  exact (lt_irrefl _ hslt)

theorem diagonal_excess_arithmetic {q : ℕ} (hq : 4 ≤ q) :
    (q*planeSize q-1)*(q+1)+(q+1)=planeSize q*(planeSize q-1) := by
  have hr := planeSize_ge_three hq
  have hqv : 1 ≤ q * planeSize q := by
    calc
      1 ≤ q * 3 := by omega
      _ ≤ q * planeSize q := Nat.mul_le_mul_left q hr
  have hvm := Nat.sub_add_cancel hqv
  have hr1 : planeSize q-1=q*q+q := by unfold planeSize; omega
  calc
    _ = (q*planeSize q-1+1)*(q+1) := by ring
    _ = (q*planeSize q)*(q+1) := by rw [hvm]
    _ = _ := by rw [hr1]; ring

theorem pair_excess_sum {q b : ℕ} (hq : 4 ≤ q)
    {B : Fin b → Finset (Fin (q * planeSize q))}
    (h : Covers (q * planeSize q) (planeSize q) 3 b B)
    (hb : b ≤ q*planeSize q) (x : Fin (q*planeSize q)) :
    (∑ y ∈ (univ \ ({x} : Finset (Fin (q*planeSize q)))),
        ((through B (insert y {x})).card - (q+1))) = q+1 := by
  have he := extension_double_count B h.1 {x}
  have hr := regular_if_le_qr hq h hb x
  simp [hr] at he
  have hpair : ∀ y ∈ (univ \ ({x} : Finset (Fin (q*planeSize q)))),
      q+1 ≤ (through B (insert y {x})).card := by
    intro y hy
    exact diagonal_pair_min hq h _ (by
      rw [card_insert_of_not_mem (mem_sdiff.mp hy).2]
      simp)
  have heq :
      (∑ y ∈ (univ \ ({x} : Finset (Fin (q*planeSize q)))),
        (((through B (insert y {x})).card - (q+1)) + (q+1))) =
      ∑ y ∈ (univ \ ({x} : Finset (Fin (q*planeSize q)))), (through B (insert y {x})).card := by
    apply sum_congr rfl
    intro y hy
    exact Nat.sub_add_cancel (hpair y hy)
  rw [sum_add_distrib, he] at heq
  simp [card_sdiff (subset_univ ({x} : Finset (Fin (q*planeSize q))))] at heq
  have ha := diagonal_excess_arithmetic hq
  omega

/-- The set of feasible block counts is nonempty when the block size
lies between the target size and the universe size. -/
theorem covering_counts_nonempty {v k t : ℕ} (ht : t ≤ k) (hk : k ≤ v) :
    ({b : ℕ | ∃ B : Fin b → Finset (Fin v), Covers v k t b B}).Nonempty := by
  classical
  let K := (univ : Finset (Fin v)).powersetCard k
  let e : ↥K ≃ Fin (Fintype.card (↥K)) := Fintype.equivFin _
  let B : Fin (Fintype.card (↥K)) → Finset (Fin v) := fun i => (e.symm i).val
  refine ⟨_, B, ?_⟩
  constructor
  · intro i
    have h := (e.symm i).property
    exact (mem_powersetCard.mp h).2
  · intro S hS
    have hcard : k-t ≤ ((univ : Finset (Fin v)) \ S).card := by
      simpa [card_sdiff (subset_univ S), hS] using Nat.sub_le_sub_right hk t
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hcard
    have hdisj : Disjoint S T := by
      apply disjoint_left.mpr
      intro x hx hxt
      exact (mem_sdiff.mp (hT hxt)).2 hx
    have hU : (S ∪ T).card = k := by
      rw [card_union_of_disjoint hdisj, hS, hTc]
      omega
    have hm : S ∪ T ∈ K := mem_powersetCard.mpr ⟨subset_univ _, hU⟩
    refine ⟨e ⟨S∪T,hm⟩, ?_⟩
    simp only [B, Equiv.symm_apply_apply]
    exact subset_union_left

theorem lower_of_no_hypothetical_diagonal {q : ℕ} (hq : 4 ≤ q)
    (hno : ∀ B : Fin (q*planeSize q) → Finset (Fin (q*planeSize q)),
      Covers (q*planeSize q) (planeSize q) 3 (q*planeSize q) B → False) :
    q*planeSize q+1 ≤ coveringNumber (q*planeSize q) (planeSize q) 3 := by
  have hr := planeSize_ge_three hq
  have hv : planeSize q ≤ q*planeSize q := by
    calc
      _ = 1 * planeSize q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hm : coveringNumber (q*planeSize q) (planeSize q) 3 ∈
      {b : ℕ | ∃ B : Fin b → Finset (Fin (q*planeSize q)),
        Covers (q*planeSize q) (planeSize q) 3 b B} :=
    Nat.sInf_mem (covering_counts_nonempty hr hv)
  obtain ⟨B,hB⟩ := hm
  have hl := covering_ge_qr hq hB
  by_contra hn
  have hEq : coveringNumber (q*planeSize q) (planeSize q) 3 = q*planeSize q := by omega
  revert B hB
  rw [hEq]
  exact fun B hB => hno B hB

#print axioms covering_counts_nonempty
#print axioms lower_of_no_hypothetical_diagonal
#print axioms extension_double_count
#print axioms diagonal_pair_min
#print axioms diagonal_point_min
#print axioms covering_ge_qr
#print axioms regular_if_le_qr
#print axioms pair_excess_sum
end DotLean002
