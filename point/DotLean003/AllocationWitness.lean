import DotLean003.AllocationCore
namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

section
variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

/-- Distinct equal-size common sets supply a witness point in one and
outside the other. This derives the pairwise overlap bound. -/
theorem distinct_core_overlap (B : I → Finset P) (C D : Finset I) (p : Finset P)
    (hC : C = labelSet B p) (hcard : C.card = D.card)
    (hne : C ≠ D) (hcommon : (commonPoints B C).card = (commonPoints B D).card)
    (L : ℕ)
    (hout : ∀ z ∉ commonPoints B D,(D.filter (fun i=>z∈B i)).card ≤ L) :
    (C∩D).card ≤ L := by
  have hne' := distinct_core_common B C D p hC hcard hne
  have hnot : ¬ commonPoints B C ⊆ commonPoints B D := by
    intro he
    exact hne' (eq_of_subset_of_card_le he (by omega))
  have hex : ∃ z∈commonPoints B C,z∉commonPoints B D := by
    by_contra! hn
    exact hnot (fun z hz=>hn z hz)
  obtain ⟨z,hzC,hzD⟩ := hex
  exact core_overlap_from_witness B C D z hzC (hout z hzD)

/-- When a common-core recipient receives a noncore transfer, it has two
incompatible label counts if f≤2. -/
theorem no_core_and_transfer_small_f (B : I → Finset P) (C : Finset I)
    (a b y : P) (q f h : ℕ)
    (hq : 4≤q) (hf : f≤2) (hh : 0<h) (hh3 : h≤3)
    (hC : C.card=q^2+q+1)
    (hab : {a,b} ⊆ commonPoints B C)
    (hrecipient : (labelSet B {a,b}).card = (q^2+q+1)+f)
    (hsource : (labelSet B {a,y}).card = q^2+q+1)
    (htriple : (labelSet B {a,b,y}).card + h = q^2+q+1)
    (houtside : ∀ z ∉ commonPoints B C,
      (C.filter (fun i=>z∈B i)).card ≤ 2*q+1) : False := by
  have hqR : (4:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hR := no_transfer_small_excess hqR
  unfold overlapCap rad at hR
  have hNat : 2*q+1+5 < q^2+q+1 := by
    have hr : (2:ℝ)*(q:ℝ)+1+5 < (q:ℝ)^2+(q:ℝ)+1 := by linarith
    exact_mod_cast hr
  have hsep : f+h+(2*q+1) < q^2+q+1 := by omega
  exact core_excludes_noncore_transfer B C a b y _ f h _ hC hab hrecipient
    hsource htriple hh houtside hsep

/-- Distinct oriented witnesses spend the actual sum of nonnegative
triple excesses. The result is strict against the desired point-pair margin. -/
theorem noncore_incoming_charge_bound
    (q f : ℝ) (hq : 4≤q) (hf : 0≤f) (U W : Finset P)
    (g charge : P→ℝ) (hWU : W⊆U)
    (hgnon : ∀ y∈U,0≤g y)
    (hg : ∀ y∈W,q^2-3≤g y)
    (htotal : ∑ y∈U,g y = tail q+(block q-2)*f)
    (hcharge : ∀ y∈W,charge y ≤ 3*ell q/2) :
    ∑ y∈W,charge y < (rad q)^2/2*(3*(f+1)/13) := by
  have hQ : 0 < q^2-3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0≤q+4 by linarith)]
  have hEll : 0≤3*ell q/2 := by unfold ell; linarith
  have hc : (W.card:ℝ)*(q^2-3) ≤ tail q+(block q-2)*f := by
    calc
      _ = ∑ _y∈W,(q^2-3) := by simp [nsmul_eq_mul] <;> ring
      _ ≤ ∑ y∈W,g y := sum_le_sum hg
      _ ≤ ∑ y∈U,g y := sum_le_sum_of_subset_of_nonneg hWU (fun y hy _=>hgnon y hy)
      _ = _ := htotal
  have hcount := (le_div_iff₀ hQ).2 hc
  calc
    _ ≤ ∑ _y∈W,3*ell q/2 := sum_le_sum hcharge
    _ = (W.card:ℝ)*(3*ell q/2) := by simp [nsmul_eq_mul] <;> ring
    _ ≤ ((tail q+(block q-2)*f)/(q^2-3))*(3*ell q/2) :=
      mul_le_mul_of_nonneg_right hcount hEll
    _ = (3*ell q/2)*((tail q+(block q-2)*f)/(q^2-3)) := by ring
    _ < _ := orientation_amount_strict hq hf

end
#print axioms distinct_core_overlap
#print axioms no_core_and_transfer_small_f
#print axioms noncore_incoming_charge_bound
end
end DotLean003.Allocation
