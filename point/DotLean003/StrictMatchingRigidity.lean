import DotLean003.StrictMatchingExtreme

open Finset
open scoped BigOperators
namespace DotLean003.Strict
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]

theorem line_load_ge (q : ℕ) (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ)
    (A : Finset PLabel) (hA : A ∈ E)
    (hcard : ∀ B∈E, B.card=q+1)
    (hinter : ∀ B∈E, (A∩B).Nonempty)
    (hnonneg : ∀ B∈E, 0≤w B) :
    (∑ v ∈ A, load E w v) ≥ (∑ B ∈ E, w B) + (q:ℝ)*w A := by
  have heq : (∑ v ∈ A, load E w v) =
      ∑ B ∈ E, ((A∩B).card : ℝ)*w B := by
    simp only [load]
    rw [sum_comm]
    apply sum_congr rfl
    intro B hB
    rw [← sum_filter]
    have hf : A.filter (fun v => v∈B) = A∩B := by ext v; simp
    rw [hf]
    simp [nsmul_eq_mul]
  rw [heq]
  have hb : ∀ B∈E, w B + (if B=A then (q:ℝ)*w A else 0) ≤ ((A∩B).card : ℝ)*w B := by
    intro B hB
    by_cases hBA : B=A
    · subst B
      simp [hcard A hA, Nat.cast_add]
      <;> linarith
    · have hc : 1≤(A∩B).card := card_pos.mpr (hinter B hB)
      have hcR : (1 : ℝ)≤((A∩B).card : ℝ) := by exact_mod_cast hc
      simp [hBA]
      calc
        w B = 1*w B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcR (hnonneg B hB)
  have hs := sum_le_sum hb
  rw [sum_add_distrib] at hs
  simpa [hA] using hs

theorem supported_scaled_weight_lt_one (q : ℕ)
    (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ)
    (A : Finset PLabel) (hA : A ∈ E)
    (hcard : ∀ B∈E, B.card=q+1)
    (hinter : ∀ B∈E, (A∩B).Nonempty)
    (hnonneg : ∀ B∈E, 0≤w B)
    (hload : ∀ v, load E w v≤1)
    (htotal : (q:ℝ) < ∑ B ∈ E, w B) :
    (q:ℝ)*w A < 1 := by
  have hl := line_load_ge q E w A hA hcard hinter hnonneg
  have hu : (∑ v ∈ A, load E w v) ≤ ∑ v∈ A, (1:ℝ) := sum_le_sum (fun v _ => hload v)
  simp [hcard A hA, Nat.cast_add] at hu
  linarith

theorem supportDegree_sum (q : ℕ) (E : Finset (Finset PLabel))
    (hcard : ∀ A∈E,A.card=q+1) :
    (∑ v : PLabel,supportDegree E v)=(q+1)*E.card := by
  have h (v : PLabel) : supportDegree E v = ∑ A∈E, if v∈A then (1:Nat) else 0 := by
    rw [←sum_filter]
    simp [supportDegree]
  simp_rw [h]
  rw [sum_comm]
  have hh (A : Finset PLabel) : (∑ v : PLabel,if v∈A then (1:Nat) else 0)=A.card := by
    rw [←sum_filter]
    have he : (univ.filter (fun v : PLabel => v∈A))=A := by ext v; simp
    rw [he]
    simp
  simp_rw [hh]
  calc
    (∑ A∈E,A.card)=∑ _A∈E,(q+1:Nat) := sum_congr rfl hcard
    _ = (q+1)*E.card := by simp [Nat.mul_comm]

theorem load_sum (q : ℕ) (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ)
    (hc : ∀ A∈E, A.card=q+1) :
    (∑ v : PLabel, load E w v) = ((q:ℝ)+1)*(∑ A ∈ E,w A) := by
  simp only [load]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [← sum_filter]
  have hf : (univ.filter (fun v : PLabel => v∈A))=A := by ext v; simp
  rw [hf]
  simp [hc A hA,nsmul_eq_mul,Nat.cast_add]

theorem saturated_degree_ge (q : ℕ) (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (v : PLabel) (hw : ∀ A∈E,(q:ℝ)*w A<1) (hl : load E w v=1) :
    q+1≤supportDegree E v := by
  classical
  let D := E.filter (fun B => v∈B)
  have hD : D.Nonempty := by
    by_contra! hn
    have he : D=∅ := not_nonempty_iff_eq_empty.mp hn
    unfold load at hl
    rw [←sum_filter,show E.filter (fun B => v∈B)=D from rfl,he] at hl
    norm_num at hl
  obtain ⟨A,hA⟩ := hD
  have h : (∑ B∈D,(q:ℝ)*w B) < ∑ _B∈D,(1:ℝ) :=
    sum_lt_sum (fun B hB => le_of_lt (hw B (mem_filter.mp hB).1)) ⟨A,hA,hw A (mem_filter.mp hA).1⟩
  have he : (∑ B∈D,w B)=1 := by
    unfold load at hl
    rw [←sum_filter] at hl
    exact hl
  rw [←mul_sum,he,mul_one] at h
  simp at h
  have hn : q < D.card := by exact_mod_cast h
  exact Nat.succ_le_of_lt hn

theorem fractional_support_rigid (q : ℕ) (E : Finset (Finset PLabel))
    (w : Finset PLabel→ℝ)
    (hlabels : Fintype.card PLabel=q^2+q+1)
    (hsize : ∀ A∈E,A.card=q+1) (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (hw : ∀ A∈E,0<w A) (hl : ∀ v,load E w v≤1)
    (hW : (q:ℝ)<∑ A∈E,w A) (hactive : E.card ≤ (saturated E w).card) :
    E.card=q^2+q+1 ∧ ∀ v,supportDegree E v=q+1 := by
  classical
  have hwq : ∀ A∈E,(q:ℝ)*w A<1 := fun A hA =>
    supported_scaled_weight_lt_one q E w A hA hsize (hmeet A hA) (fun B hB => le_of_lt (hw B hB)) hl hW
  let U := saturated E w
  change E.card ≤ U.card at hactive
  have hU (v : PLabel) (hv : v∈U) : q+1≤supportDegree E v :=
    saturated_degree_ge q E w v hwq (mem_filter.mp hv).2
  have hinc := supportDegree_sum q E hsize
  have hdeg : (q+1)*U.card≤∑ v∈U,supportDegree E v := by
    simpa [Nat.mul_comm] using (sum_le_sum hU)
  have hsub : (∑ v∈U,supportDegree E v)≤∑ v : PLabel,supportDegree E v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hc : U.card=E.card := by
    apply le_antisymm _ hactive
    by_contra! hnot
    have hlt : (q+1)*E.card < (q+1)*U.card :=
      Nat.mul_lt_mul_of_pos_left hnot (show 0<q+1 by omega)
    rw [hinc] at hsub
    exact (not_lt_of_ge (hdeg.trans hsub)) hlt
  have hused (v : PLabel) (hv : v∉U) : supportDegree E v=0 := by
    by_contra hn
    have hpos : 0<supportDegree E v := Nat.pos_of_ne_zero hn
    have hs : (∑ v∈U,supportDegree E v)+supportDegree E v≤∑ v : PLabel,supportDegree E v := by
      calc
        _ = supportDegree E v + ∑ j∈U,supportDegree E j := by ring
        _ = ∑ j∈insert v U,supportDegree E j := (sum_insert hv).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [hinc,←hc] at hs
    have hsumle := (Nat.add_le_add_right hdeg (supportDegree E v)).trans hs
    have hsumlt : (q+1)*U.card < (q+1)*U.card+supportDegree E v := by
      simpa using Nat.add_lt_add_left hpos ((q+1)*U.card)
    exact (not_lt_of_ge hsumle) hsumlt
  have hzero (v : PLabel) (hv : v∉U) : load E w v=0 := by
    have hz := hused v hv
    unfold supportDegree at hz
    have he := card_eq_zero.mp hz
    unfold load
    rw [←sum_filter,he]
    simp
  have hload : (∑ v : PLabel,load E w v)=(U.card:ℝ) := by
    have hfun (v : PLabel) : load E w v=if v∈U then 1 else 0 := by
      by_cases hv : v∈U
      · simp [hv,(mem_filter.mp hv).2]
      · simp [hv,hzero v hv]
    simp_rw [hfun,←sum_filter]
    have hf : (univ.filter (fun v : PLabel => v∈U))=U := by ext v; simp
    rw [hf]
    simp
  have ht := load_sum q E w hsize
  rw [hload] at ht
  have hu : U.card≤q^2+q+1 := by
    have hc := card_le_card (subset_univ U)
    simpa [hlabels] using hc
  have hmul : ((q:ℝ)+1)*(q:ℝ)<((q:ℝ)+1)*(∑ A∈E,w A) :=
    mul_lt_mul_of_pos_left hW (by positivity)
  rw [←ht] at hmul
  have hnat : (q+1)*q<U.card := by exact_mod_cast hmul
  have harith : (q+1)*q=q^2+q := by ring
  rw [harith] at hnat
  have hUcard : U.card=q^2+q+1 := by omega
  have hfull : U=(univ : Finset PLabel) := eq_of_subset_of_card_le (subset_univ _) (by simp [hlabels,hUcard])
  have hE : E.card=q^2+q+1 := hc.symm.trans hUcard
  refine ⟨hE, ?_⟩
  intro v
  have hv : v∈U := by simp [hfull]
  have hlow := hU v hv
  by_contra hn
  have hvlt : q+1<supportDegree E v := lt_of_le_of_ne hlow (Ne.symm hn)
  have hlt : (∑ v : PLabel,(q+1:Nat)) < ∑ v : PLabel,supportDegree E v :=
    sum_lt_sum (fun j _ => hU j (by simp [hfull])) ⟨v,mem_univ _,hvlt⟩
  have hsum : (∑ _v : PLabel,(q+1:Nat)) = (q+1)*(q^2+q+1) := by simp [hlabels,Nat.mul_comm]
  rw [hsum,hinc,hE] at hlt
  exact (lt_irrefl _) hlt

#print axioms supported_scaled_weight_lt_one
#print axioms fractional_support_rigid
end DotLean003.Strict
