import DotLean003.RetainedRows
import DotLean003.AllocationArithmetic

/-! Actual confinement and minimum-omission counting for §7 of the
strength-four manuscript. Witnesses are points, after separate proof of
orientation exclusion. The counting is independent of any tie-breaking. -/

namespace DotLean003
namespace Compression
open Finset
open scoped BigOperators
open DotLean002
set_option maxHeartbeats 2000000

variable {q : ℕ}

theorem triple_labels_subset_pair (B : Spectral.Family q) (a b z : Spectral.Pt q) :
    through B ({a,b,z} : Finset (Spectral.Pt q)) ⊆ through B {a,b} := by
  apply through_mono
  intro x hx
  simp only [mem_insert,mem_singleton] at hx ⊢
  tauto

/-- A witness outside the chosen selected set would have at least r−7
incidences in the retained label set. At q=4 this is 14, while the
tail bound is 13. Thus all witnesses are confined, irrespective of their
orientation. -/
theorem unit_witness_confinement (hq : 4 ≤ q) (B : Spectral.Family q)
    (a b : Spectral.Pt q) (hab : a ≠ b)
    (S : Finset (Spectral.Pt q)) (hS : S.card=q+1)
    (habS : ({a,b}:Finset (Spectral.Pt q)) ⊆ S)
    (I U : Finset (Spectral.Pt q)) (hUI : U ⊆ I)
    (P : Finset (Spectral.Pt q)) (hP : P=through B {a,b})
    (hPcard : P.card=r q+1) (hUP : U ⊆ P)
    (h : ℕ) (hUcard : U.card+h=r q) (hh : h ≤ 3)
    (hOutside : ∀ z ∉ S,(I.filter (fun i=>z ∈ B i)).card ≤ 2*(q+1)+3)
    (W : Finset (Spectral.Pt q))
    (hW : ∀ z ∈ W, z ≠ a ∧ z ≠ b ∧
      (through B ({a,b,z}:Finset (Spectral.Pt q))).card+3 ≥ r q) :
    W ⊆ S\{a,b} ∧ W.card ≤ q-1 := by
  have hmargin : 2*(q+1)+3+7 < r q := by
    unfold r
    have h := witness_confinement (q:=(q:ℝ)) (by exact_mod_cast hq)
    have hreal : (2:ℝ)*((q:ℝ)+1)+3+7 < (q:ℝ)^2+(q:ℝ)+1 := by linarith only [h]
    exact_mod_cast hreal
  have hsub : W ⊆ S\{a,b} := by
    intro z hz
    have hzData := hW z hz
    have hzS : z ∈ S := by
      by_contra hout
      let Z := through B ({a,b,z}:Finset (Spectral.Pt q))
      have hZP : Z ⊆ P := by rw [hP]; exact triple_labels_subset_pair B a b z
      have hUZ : (U∩Z).card ≤ (I.filter (fun i=>z ∈ B i)).card := by
        apply card_le_card
        intro i hi
        obtain ⟨hiU,hiZ⟩ := mem_inter.mp hi
        exact mem_filter.mpr ⟨hUI hiU,(mem_filter.mp hiZ).2 (by simp)⟩
      have hcount := card_union_add_card_inter U Z
      have hUnion := card_le_card (union_subset hUP hZP)
      rw [hPcard] at hUnion
      have hOut := hOutside z hout
      have hcountZ := hzData.2.2
      change Z.card+3 ≥ r q at hcountZ
      omega
    apply mem_sdiff.mpr
    refine ⟨hzS,?_⟩
    simp [hzData.1,hzData.2.1]
  have hc := card_le_card hsub
  have hPairCard : ({a,b}:Finset (Spectral.Pt q)).card=2 := by simp [hab]
  rw [card_sdiff habS, hS,hPairCard] at hc
  exact ⟨hsub,by omega⟩

/-- Outside the selected q−1 points and the two source endpoints, the
tail excess sum bounds each actual signature multiplicity. -/
theorem outside_selected_degree_bound (B : Spectral.Family q)
    (S T : Finset (Spectral.Pt q)) (X : ℕ)
    (htail : (∑ z ∈ (univ\S)\T, ((through B (insert z S)).card-(q+1)))=q+1+X)
    (z : Spectral.Pt q) (hz : z ∉ S∪T) :
    ((through B S).filter (fun i=>z ∈ B i)).card ≤ 2*(q+1)+X := by
  have hzS : z ∉ S := fun h=>hz (mem_union.mpr (Or.inl h))
  have hzT : z ∉ T := fun h=>hz (mem_union.mpr (Or.inr h))
  have hm : z ∈ ((univ:Finset (Spectral.Pt q))\S)\T :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzS⟩,hzT⟩
  have hh := single_le_sum
    (f:=fun x : Spectral.Pt q => (through B (insert x S)).card-(q+1))
    (fun _ _=>Nat.zero_le _) hm
  rw [htail] at hh
  change (through B (insert z S)).card - (q+1) ≤ q+1+X at hh
  rw [signature_filter_eq]
  omega

section Omissions
variable {α : Type*} [DecidableEq α]

/-- A minimum positive omission of size h forces each positive omitted
point to consume at least h units of the selected omission budget. -/
theorem positive_omission_counts (T : Finset α) (miss : α → ℕ) (X h : ℕ)
    (hsum : ∑ z ∈ T,miss z=X)
    (hmin : ∀ (z : α), z ∈ T → 0 < miss z → h ≤ miss z) :
    (T.filter (fun z=>0 < miss z)).card*h ≤ X := by
  let P := T.filter (fun z=>0 < miss z)
  calc
    _ = ∑ _z ∈ P,h := by simp [P,Nat.mul_comm]
    _ ≤ ∑ z ∈ P,miss z := sum_le_sum (fun z hz =>
      hmin z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
    _ ≤ ∑ z ∈ T,miss z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _=>Nat.zero_le _)
    _ = X := hsum

theorem full_plus_positive (T : Finset α) (miss : α → ℕ) :
    (T.filter (fun z=>miss z=0)).card+
      (T.filter (fun z=>0 < miss z)).card=T.card := by
  let F := T.filter (fun z=>miss z=0)
  let P := T.filter (fun z=>0 < miss z)
  have he : T\F=P := by
    ext z
    simp only [F,P,mem_sdiff,mem_filter]
    constructor
    · rintro ⟨hz, hnot⟩
      exact ⟨hz, by have hn : miss z ≠ 0 := fun he => hnot ⟨hz,he⟩; omega⟩
    · rintro ⟨hz,hpos⟩
      exact ⟨hz, fun he => by have := he.2; omega⟩
  change F.card+P.card=T.card
  rw [←he,card_sdiff (filter_subset _ _)]
  have hc := card_le_card (show F ⊆ T from filter_subset _ _)
  change F.card+(T.card-F.card)=T.card
  omega

/-- A split of omissions cannot have minimum 1 and total 3 when
concentration has already established that a single point accounts for 3. -/
theorem min_one_total_le_two (T : Finset α) (miss : α → ℕ) (X : ℕ)
    (hsum : ∑ z ∈ T,miss z=X) (hX : X ≤ 3)
    (w : α) (hw : w ∈ T) (hw1 : miss w=1)
    (h3 : X=3 → ∃ z ∈ T,miss z=3) : X ≤ 2 := by
  by_contra! hn
  have hX3 : X=3 := by omega
  obtain ⟨z,hz,hz3⟩ := h3 hX3
  have hne : w ≠ z := by intro he; rw [he] at hw1; omega
  have hsub : ({w,z}:Finset α) ⊆ T := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hw
    · exact hz
  have hsum2 : (∑ a ∈ ({w,z}:Finset α),miss a) ≤ X := by
    rw [←hsum]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)
  rw [sum_insert (by simpa using hne),sum_singleton,hw1,hz3] at hsum2
  omega

/-- Exact full-signature lower bounds needed for the retained-row table.
For h ≥ 2 only one selected signature can be incomplete; for h=1 at most
two can be incomplete; at q ≥ 6 at most one can be incomplete. -/
private theorem partition_full_lower {q t f p c : ℕ}
    (hq : 1 ≤ q) (ht : t = q-1) (hfp : f+p=t) (hp : p ≤ c) :
    q ≤ f+c+1 := by omega

theorem full_signature_counts (T : Finset α) (miss : α → ℕ) (q X h : ℕ)
    (hq : 4 ≤ q) (hT : T.card=q-1) (hsum : ∑ z ∈ T,miss z=X)
    (w : α) (hw : w ∈ T) (hmiss : miss w=h) (hh : 0 < h)
    (hmin : ∀ (z : α), z ∈ T → 0 < miss z → h ≤ miss z)
    (h4 : q=4 → X ≤ 3) (h5 : q=5 → X ≤ 2) (h6 : 6 ≤ q → X ≤ 1)
    (h3 : X=3 → ∃ z ∈ T,miss z=3) :
    h ≤ X ∧ X ≤ 3 ∧
    (h=1 → X ≤ 2) ∧
    (2 ≤ h → X=h) ∧
    (h=1 → q ≤ (T.filter (fun z=>miss z=0)).card+3) ∧
    (2 ≤ h → q ≤ (T.filter (fun z=>miss z=0)).card+2) ∧
    (6 ≤ q → h=1 ∧ X=1 ∧ q ≤ (T.filter (fun z=>miss z=0)).card+2) := by
  let F := T.filter (fun z=>miss z=0)
  let P := T.filter (fun z=>0 < miss z)
  have hWX := single_le_sum (f:=miss) (fun _ _=>Nat.zero_le _) hw
  rw [hsum,hmiss] at hWX
  have hX3 : X ≤ 3 := by
    by_cases he : q=4
    · exact h4 he
    by_cases he' : q=5
    · have := h5 he'; omega
    · have := h6 (by omega); omega
  have hP := positive_omission_counts T miss X h hsum hmin
  change P.card*h ≤ X at hP
  have hFP := full_plus_positive T miss
  change F.card+P.card=T.card at hFP
  have hX2 : h=1 → X ≤ 2 := by
    intro he
    exact min_one_total_le_two T miss X hsum hX3 w hw (by omega) h3
  have hP1 : 2 ≤ h → P.card ≤ 1 := by
    intro h2
    by_contra! hbad
    have hm := Nat.mul_le_mul (show 2 ≤ P.card by omega) h2
    omega
  have hwP : w ∈ P := mem_filter.mpr ⟨hw,by omega⟩
  have hXh : 2 ≤ h → X=h := by
    intro h2
    have hp1 := hP1 h2
    have hPset : P={w} := by
      symm
      apply eq_of_subset_of_card_le
      · exact singleton_subset_iff.mpr hwP
      · simp; omega
    have hsumP : ∑ z ∈ P,miss z=X := by
      rw [←hsum]
      unfold P
      rw [sum_filter]
      apply sum_congr rfl
      intro z hz
      split
      · rfl
      · omega
    rw [hPset,sum_singleton,hmiss] at hsumP
    omega
  refine ⟨hWX,hX3,hX2,hXh,?_,?_,?_⟩
  · intro h1
    have hhx := hX2 h1
    rw [h1,Nat.mul_one] at hP
    change q ≤ F.card+3
    have hp2 : P.card ≤ 2 := le_trans hP hhx
    simpa [Nat.add_assoc] using partition_full_lower (le_trans (by decide : 1 ≤ 4) hq) hT hFP hp2
  · intro h2
    have hp1 := hP1 h2
    change q ≤ F.card+2
    simpa [Nat.add_assoc] using partition_full_lower (le_trans (by decide : 1 ≤ 4) hq) hT hFP hp1
  · intro hq6
    have hxx := h6 hq6
    have he : h=1 := by omega
    rw [he,Nat.mul_one] at hP
    change h=1 ∧ X=1 ∧ q ≤ F.card+2
    have h1X : 1 ≤ X := by simpa [he] using hWX
    have hxe : X=1 := le_antisymm hxx h1X
    have hp1 : P.card ≤ 1 := le_trans hP hxx
    exact ⟨he,hxe,by simpa [Nat.add_assoc] using partition_full_lower (le_trans (by decide : 1 ≤ 4) hq) hT hFP hp1⟩

end Omissions

/-- The manuscript's maximum source deviation for a given minimum positive
omission h. Only the valid h ranges are used by unit-capacity proofs. -/
noncomputable def sourceCap (q h : ℕ) : ℝ :=
  if h=1 then 3*((q:ℝ)+1)
  else if q=4 then (if h=2 then 7 else 1)
  else if q=5 then 2 else 0

theorem sourceCap_nonnegative (q h : ℕ) : 0 ≤ sourceCap q h := by
  by_cases h1 : h=1 <;> by_cases h4 : q=4 <;> by_cases h5 : q=5 <;> by_cases h2 : h=2 <;>
    simp [sourceCap,h1,h4,h5,h2] <;> positivity

theorem sourceCap_monotone_valid {q h h' : ℕ} (hq : 4 ≤ q) (hpos : 0 < h) (hmin : h ≤ h')
    (h4 : q=4 → h' ≤ 3) (h5 : q=5 → h' ≤ 2) (h6 : 6 ≤ q → h' ≤ 1) :
    sourceCap q h' ≤ sourceCap q h := by
  by_cases he : q=4
  · subst q
    have hh' := h4 rfl
    have hh : h ≤ 3 := le_trans hmin hh'
    have hpos' : 0 < h' := lt_of_lt_of_le hpos hmin
    interval_cases h <;> interval_cases h' <;> norm_num [sourceCap] at *
  by_cases he5 : q=5
  · subst q
    have hh' := h5 rfl
    have hh : h ≤ 2 := le_trans hmin hh'
    have hpos' : 0 < h' := lt_of_lt_of_le hpos hmin
    interval_cases h <;> interval_cases h' <;> norm_num [sourceCap] at *
  · have hh' := h6 (by omega)
    have heq : h'=h := by omega
    rw [heq]


/-- Convert the actual source polynomial into the h-dependent envelope
used by the minimum-witness charge sum. -/
theorem sourceCap_from_poly (q h X : ℕ) (d : ℝ)
    (hq : 4 ≤ q) (hh : 0 < h) (hHX : h ≤ X)
    (h1 : h=1 → X ≤ 2) (h2 : 2 ≤ h → X=h)
    (h4 : q=4 → X ≤ 3) (h5 : q=5 → X ≤ 2) (h6 : 6 ≤ q → X ≤ 1)
    (hd : d ≤ Allocation.poly (q:ℝ) (X:ℝ)) :
    d ≤ sourceCap q h := by
  by_cases he : h=1
  · have ht := h1 he
    have hx : (X:ℝ)=1∨(X:ℝ)=2 := by
      have hx' : X=1∨X=2 := by omega
      rcases hx' with e|e
      · exact Or.inl (by exact_mod_cast e)
      · exact Or.inr (by exact_mod_cast e)
    have hbound := Allocation.source_h1_bound (by exact_mod_cast hq) hx hd
    simpa [sourceCap,he,Allocation.ell] using hbound
  have hXh := h2 (by omega)
  by_cases he4 : q=4
  · have hX3 := h4 he4
    have hh' : h=2∨h=3 := by omega
    rcases hh' with he2|he3
    · have hXX : X=2 := by omega
      exact hd.trans (by rw [he4,he2,hXX]; norm_num [sourceCap,Allocation.poly,Allocation.ell])
    · have hXX : X=3 := by omega
      exact hd.trans (by rw [he4,he3,hXX]; norm_num [sourceCap,Allocation.poly,Allocation.ell])
  by_cases he5 : q=5
  · have hX2 := h5 he5
    have he2 : h=2 := by omega
    have heX : X=2 := by omega
    exact hd.trans (by rw [he5,he2,heX]; norm_num [sourceCap,Allocation.poly,Allocation.ell])
  · have hX1 := h6 (by omega)
    omega

/-- Because the witness attaining h is chosen with minimum omission count,
all incoming charges are bounded by the same source envelope at h. -/
theorem incoming_charge_min_omission {α : Type*} [DecidableEq α]
    (W : Finset α) (q h : ℕ) (hq : 4 ≤ q) (hpos : 0 < h)
    (omission : α → ℕ) (charge : α → ℝ)
    (hcard : W.card ≤ q-1)
    (hmin : ∀ (z : α), z ∈ W → h ≤ omission z)
    (h4 : ∀ (z : α), z ∈ W → q = 4 → omission z ≤ 3)
    (h5 : ∀ (z : α), z ∈ W → q = 5 → omission z ≤ 2)
    (h6 : ∀ (z : α), z ∈ W → 6 ≤ q → omission z ≤ 1)
    (hcharge : ∀ (z : α), z ∈ W → charge z ≤ sourceCap q (omission z)/2) :
    ∑ z ∈ W,charge z ≤ ((q:ℝ)-1)*sourceCap q h/2 := by
  have hc : (W.card:ℝ) ≤ (q:ℝ)-1 := by
    have hcN : W.card+1 ≤ q := by omega
    have hcR : (W.card:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast hcN
    linarith only [hcR]
  calc
    _ ≤ ∑ _z ∈ W,(sourceCap q h/2) := by
      apply sum_le_sum
      intro z hz
      exact (hcharge z hz).trans (div_le_div_of_nonneg_right
        (sourceCap_monotone_valid hq hpos (hmin z hz) (h4 z hz) (h5 z hz) (h6 z hz))
        (by norm_num))
    _ = (W.card:ℝ)*(sourceCap q h/2) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_right hc (show 0 ≤ sourceCap q h/2 by
        exact div_nonneg (sourceCap_nonnegative q h) (by norm_num))
      nlinarith only [hp]

#print axioms unit_witness_confinement
#print axioms full_signature_counts
#print axioms incoming_charge_min_omission

end Compression
end DotLean003
