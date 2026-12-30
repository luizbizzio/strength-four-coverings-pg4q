import DotLean003.RetainedRows
import DotLean003.AllocationCoreShares

/-! Unit-excess recipient containing a core: actual outside-block
intersection estimate, positive pair count, and shared-charge inequality. -/

namespace DotLean003
namespace Compression
open Finset
open scoped BigOperators
open DotLean002
set_option maxHeartbeats 2000000

variable {q : ℕ}

/-- The single additional label outside a core has bounded signed
intersection with the core. The tail excess sum is precisely ℓ. -/
theorem core_extra_label_bound (B : Spectral.Family q) (hB : Spectral.Regular q B)
    (C S : Finset (Spectral.Pt q)) (hS : S=Allocation.commonPoints B C)
    (hC : C.card=r q) (hSc : S.card=q+1)
    (hmin : ∀ z ∉ S,q+1 ≤ (C.filter (fun i=>z ∈ B i)).card)
    (hTail : ∑ z ∈ univ\S,((C.filter (fun i=>z ∈ B i)).card-(q+1))=q+1)
    (e : Spectral.Pt q) (he : e ∉ C) :
    ∑ i ∈ C,Spectral.Delta B e i ≤ 
      (r q:ℝ)+(((B e∩S).card:ℝ)-2)*(q:ℝ)^2 := by
  let L : ℝ := (q:ℝ)+1
  let u : ℝ := (B e∩S).card
  let E (z : Spectral.Pt q) := ((C.filter (fun i=>z ∈ B i)).card:ℝ)-L
  let mult (z : Spectral.Pt q) : ℝ := ((C.filter (fun i=>z ∈ B i)).card:ℝ)
  have hCommon (z : Spectral.Pt q) (hz : z ∈ S) : mult z=(r q:ℝ) := by
    rw [hS] at hz
    have hm : ∀ i ∈ C,z ∈ B i := by
      simpa [Allocation.commonPoints] using hz
    have hfilter : C.filter (fun i=>z ∈ B i)=C := filter_eq_self.mpr hm
    dsimp [mult]
    rw [hfilter,hC]
  have hEnon (z : Spectral.Pt q) (hz : z ∉ S) : 0 ≤ E z := by
    have hn : L ≤ mult z := by dsimp [L,mult]; exact_mod_cast hmin z hz
    exact sub_nonneg.mpr hn
  have hTailR : ∑ z ∈ univ\S,E z=L := by
    have ht : ((∑ z ∈ univ\S,((C.filter (fun i=>z ∈ B i)).card-(q+1)):ℕ):ℝ)=
        ∑ z ∈ univ\S,E z := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro z hz
      rw [Nat.cast_sub (hmin z (mem_sdiff.mp hz).2)]
      dsimp [E,L]
      push_cast <;> rfl
    rw [hTail] at ht
    push_cast at ht
    exact ht.symm
  have htailSub : (B e\S) ⊆ univ\S := by
    intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩
  have hSumE : ∑ z ∈ B e\S,E z ≤ L :=
    (sum_le_sum_of_subset_of_nonneg htailSub (fun z hz _=>hEnon z (mem_sdiff.mp hz).2)).trans
      (le_of_eq hTailR)
  have hEq : B e\(B e∩S)=B e\S := by ext z <;> simp <;> tauto
  have hsplit : (∑ z ∈ B e,mult z) = (∑ z ∈ B e\S,mult z)+∑ z ∈ B e∩S,mult z := by
    have h := sum_sdiff (f:=mult) (inter_subset_left : B e∩S ⊆ B e)
    rw [hEq] at h
    exact h.symm
  have hcard : ((B e\S).card:ℝ)=(k q:ℝ)-u := by
    rw [←hEq,card_sdiff inter_subset_left,
      Nat.cast_sub (card_le_card inter_subset_left),hB.uniform]
  have hSumIn : ∑ z ∈ B e∩S,mult z=(r q:ℝ)*u := by
    calc
      _ = ∑ _z ∈ B e∩S,(r q:ℝ) := by
        apply sum_congr rfl
        intro z hz
        exact hCommon z (mem_inter.mp hz).2
      _ = _ := by simp [nsmul_eq_mul,u,mul_comm]
  have hSumOut : ∑ z ∈ B e\S,mult z ≤ ((k q:ℝ)-u)*L+L := by
    have hterm (z : Spectral.Pt q) : mult z=L+E z := by dsimp [E,mult]; ring
    simp_rw [hterm,sum_add_distrib]
    rw [sum_const,nsmul_eq_mul,hcard]
    linarith only [hSumE]
  have hDelta : (∑ i ∈ C,Spectral.Delta B e i) =
      (∑ i ∈ C,((B e∩B i).card:ℝ))-(r q:ℝ)^2 := by
    calc
      _ = ∑ i ∈ C,(((B e∩B i).card:ℝ)-(r q:ℝ)) := by
        apply sum_congr rfl
        intro i hi
        have hne : e ≠ i := by intro hh; subst i; exact he hi
        simp [Spectral.Delta,hne]
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hC,pow_two]
  rw [hDelta,row_intersection_count]
  change (∑ z ∈ B e,mult z)-(r q:ℝ)^2 ≤ (r q:ℝ)+(u-2)*(q:ℝ)^2
  have hpoly : (r q:ℝ)*u+((k q:ℝ)-u)*L+L-(r q:ℝ)^2 =
      (r q:ℝ)+(u-2)*(q:ℝ)^2 := by
    dsimp [L]
    simp only [k,r,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
    ring
  rw [←hpoly,hsplit,hSumIn]
  linarith only [hSumOut]

/-- All pairs in the extra block's intersection with the common set
are positive recipients of the core. -/
theorem extra_label_positive_pairs (B : Spectral.Family q)
    (C : Finset (Spectral.Pt q)) (hC : C.card=r q)
    (e : Spectral.Pt q) (he : e ∉ C) :
    Nat.choose (B e∩Allocation.commonPoints B C).card 2 ≤ 
      (Allocation.positivePairs B C (r q)).card := by
  have hsub :
      (B e∩Allocation.commonPoints B C).powersetCard 2 ⊆ 
        Allocation.positivePairs B C (r q) := by
    intro p hp
    have hpdata := mem_powersetCard.mp hp
    have hpS : p ⊆ Allocation.commonPoints B C := fun z hz=>
      (mem_inter.mp (hpdata.1 hz)).2
    have hpB : p ⊆ B e := fun z hz=>(mem_inter.mp (hpdata.1 hz)).1
    have hCI : C ⊆ Allocation.labelSet B p := Allocation.common_label_subset B C hpS
    have heI : e ∈ Allocation.labelSet B p := mem_filter.mpr ⟨mem_univ _,hpB⟩
    have hIns : insert e C ⊆ Allocation.labelSet B p := insert_subset_iff.mpr ⟨heI,hCI⟩
    have hc := card_le_card hIns
    rw [card_insert_of_not_mem he,hC] at hc
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hpS,hpdata.2⟩,by omega⟩
  have hh := card_le_card hsub
  rwa [card_powersetCard] at hh

theorem choose_two_formula_pos (u : ℕ) (hu : 0 < u) :
    2*Nat.choose u 2=(u-1)*u := by
  cases u with
  | zero => omega
  | succ t => simpa [Nat.succ_eq_add_one] using Allocation.choose_succ_two t

theorem one_positive_pair_forces_two {u : ℕ} (hu : 2 ≤ u)
    (hchoose : Nat.choose u 2 ≤ 1) : u=2 := by
  by_contra! hn
  have hu3 : 3 ≤ u := by omega
  have hchooseEq := choose_two_formula_pos u (by omega)
  have hprod := Nat.mul_le_mul (show 2 ≤ u-1 by omega) hu3
  omega

/-- Containing core case of Proposition 7.1. A unit-excess pair extends
the core by exactly one block. The charge is its actual core share. -/
theorem containing_core_unit_capacity (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B)
    (C P Rpair : Finset (Spectral.Pt q)) (hC : C.card=r q)
    (hS : (Allocation.commonPoints B C).card=q+1)
    (hRpair : Rpair.card=2) (hRS : Rpair ⊆ Allocation.commonPoints B C)
    (hP : P=through B Rpair) (hPcard : P.card=r q+1)
    (hCP : C ⊆ P) (hdC : Spectral.d B C ≤ (r q:ℝ))
    (hmin : ∀ z ∉ Allocation.commonPoints B C,q+1 ≤ (C.filter (fun i=>z ∈ B i)).card)
    (hTail : ∑ z ∈ univ\Allocation.commonPoints B C,
      ((C.filter (fun i=>z ∈ B i)).card-(q+1))=q+1) :
    Spectral.d B P+Allocation.coreCharge B C (r q) (Spectral.d B) ≤ 
      (r q:ℝ)*((r q:ℝ)+1)/2 := by
  let S := Allocation.commonPoints B C
  let M : ℝ := (q:ℝ)*((q:ℝ)+1)/2
  let p := (Allocation.positivePairs B C (r q)).card
  let j := Allocation.coreCharge B C (r q) (Spectral.d B)
  have hdiff : (P\C).card=1 := by rw [card_sdiff hCP,hPcard]; omega
  obtain ⟨e,heq⟩ := card_eq_one.mp hdiff
  have hePC : e ∈ P\C := by rw [heq]; simp
  have heC : e ∉ C := (mem_sdiff.mp hePC).2
  have heP : e ∈ P := (mem_sdiff.mp hePC).1
  have hUnion : C∪{e}=P := by
    ext i
    simp only [mem_union,mem_singleton]
    constructor
    · rintro (h|rfl)
      · exact hCP h
      · exact heP
    · intro hi
      by_cases hci : i ∈ C
      · exact Or.inl hci
      · have hip : i ∈ P\C := mem_sdiff.mpr ⟨hi,hci⟩
        rw [heq,mem_singleton] at hip
        exact Or.inr hip
  have hdis : Disjoint C ({e}:Finset (Spectral.Pt q)) := by
    simp [heC]
  let u := (B e∩S).card
  have hu2 : 2 ≤ u := by
    have heI : e ∈ through B Rpair := by rwa [←hP]
    have hBpair : Rpair ⊆ B e := (mem_filter.mp heI).2
    have hsub : Rpair ⊆ B e∩S := fun z hz=>mem_inter.mpr ⟨hBpair hz,hRS hz⟩
    have hc := card_le_card hsub
    rwa [hRpair] at hc
  have huTop : u ≤ q+1 := by
    have hh := card_le_card (inter_subset_right : B e∩S ⊆ S)
    rw [hS] at hh
    exact hh
  have hChoose : Nat.choose u 2 ≤ p := extra_label_positive_pairs B C hC e heC
  have hp : 0 < p := by
    by_contra! hnp
    have hchooseEq := choose_two_formula_pos u (by omega)
    have hm := Nat.mul_le_mul (show 1 ≤ u-1 by omega) hu2
    omega
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hExtra := core_extra_label_bound B hB C S rfl hC hS hmin hTail e heC
  have hSplit := rect_union (Spectral.Delta B) (Spectral.block_deviation_symmetric B) C {e} hdis
  rw [hUnion] at hSplit
  have hRect : rectSum (Spectral.Delta B) C {e}=∑ i ∈ C,Spectral.Delta B e i := by
    unfold rectSum
    simp_rw [sum_singleton,Spectral.block_deviation_symmetric B _ e]
  have hZero : rectSum (Spectral.Delta B) {e} {e}=0 := by simp [rectSum,Spectral.Delta]
  rw [hRect,hZero] at hSplit
  have hdP : Spectral.d B P ≤ 2*(r q:ℝ)+((u:ℝ)-2)*(q:ℝ)^2 := by
    change rectSum (Spectral.Delta B) C C/2 ≤ (r q:ℝ) at hdC
    change (rectSum (Spectral.Delta B) P P)/2 ≤ _
    change (∑ i ∈ C,Spectral.Delta B e i) ≤ (r q:ℝ)+((u:ℝ)-2)*(q:ℝ)^2 at hExtra
    nlinarith only [hSplit,hdC,hExtra]
  have hpart := Allocation.core_pair_partition B C (r q) hC
  rw [hS] at hpart
  have hpartR : (p:ℝ)+((Allocation.tightPairs B C (r q)).card:ℝ)=
      (Nat.choose (q+1) 2:ℝ) := by exact_mod_cast hpart
  have hchooseR : 2*(Nat.choose (q+1) 2:ℝ)=(q:ℝ)*((q:ℝ)+1) := by
    exact_mod_cast Allocation.choose_succ_two q
  have heT : ((Allocation.tightPairs B C (r q)).card:ℝ)=M-(p:ℝ) := by
    dsimp [M]
    linarith only [hpartR,hchooseR]
  have hT0 : 0 ≤ M-(p:ℝ) := by rw [←heT]; positivity
  have hCharge : j ≤ (M-(p:ℝ))*(r q:ℝ)/(p:ℝ) := by
    unfold j Allocation.coreCharge
    change ((Allocation.tightPairs B C (r q)).card:ℝ)*Spectral.d B C/(p:ℝ) ≤ _
    rw [heT]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdC hT0) hpR.le
  have hMrel : M+1 = ((r q:ℝ)+1)/2 := by dsimp [M,r]; push_cast; ring
  change Spectral.d B P+j ≤ (r q:ℝ)*((r q:ℝ)+1)/2
  by_cases hp1 : p=1
  · have hu : u=2 := one_positive_pair_forces_two hu2 (by simpa [hp1] using hChoose)
    rw [hu] at hdP
    norm_num at hdP
    rw [hp1] at hCharge
    norm_num at hCharge
    nlinarith only [hdP,hCharge,congrArg (fun x:ℝ=>x*(r q:ℝ)) hMrel]
  · have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
    have hM0 : 0 ≤ M := by dsimp [M]; positivity
    have hr0 : 0 ≤ (r q:ℝ) := by positivity
    have hshare : (M-(p:ℝ))*(r q:ℝ)/(p:ℝ) ≤ (M-2)*(r q:ℝ)/2 := by
      apply (div_le_iff₀ hpR).2
      have hp := mul_nonneg (mul_nonneg hM0 hr0) (sub_nonneg.mpr hp2)
      nlinarith only [hp]
    have huTopR : (u:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast huTop
    have hdP' : Spectral.d B P ≤ 2*(r q:ℝ)+((q:ℝ)-1)*(q:ℝ)^2 := by
      have hp := mul_le_mul_of_nonneg_right huTopR (sq_nonneg (q:ℝ))
      nlinarith only [hdP,hp]
    have hCap := capacity_unit_core (q:=(q:ℝ)) (by exact_mod_cast hq)
    have hCharge' := hCharge.trans hshare
    simp only [r,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hdP' hCharge' ⊢
    dsimp [M] at hCharge'
    nlinarith only [hCap,hdP',hCharge']

#print axioms containing_core_unit_capacity
end Compression
end DotLean003
