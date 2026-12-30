import DotLean003.FinalPointUnit

namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
set_option maxHeartbeats 3000000
variable {q : ℕ}

theorem core_envelope_bound (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (u : Finset (Spectral.Pt q)) :
    coreEnvelope B u ≤ ((incomingCores B u).card:ℝ)*((r q:ℝ)^2/2) := by
  unfold coreEnvelope
  calc
    _ ≤ ∑ _C ∈ incomingCores B u,((r q:ℝ)^2/2) :=
      sum_le_sum (fun C hC=>(incoming_core_charge_lt hq B hB cover u C hC).le)
    _ = _ := by simp [nsmul_eq_mul]

theorem core_envelope_strict (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (u : Finset (Spectral.Pt q)) (hne : (incomingCores B u).Nonempty) :
    coreEnvelope B u < ((incomingCores B u).card:ℝ)*((r q:ℝ)^2/2) := by
  obtain ⟨C,hC⟩ := hne
  unfold coreEnvelope
  calc
    _ < ∑ _D ∈ incomingCores B u,((r q:ℝ)^2/2) :=
      sum_lt_sum (fun D hD=>(incoming_core_charge_lt hq B hB cover u D hD).le)
        ⟨C,hC,incoming_core_charge_lt hq B hB cover u C hC⟩
    _ = _ := by simp [nsmul_eq_mul]

/-- All positive pair recipients of excess ≥ 2 are strictly below their
actual point capacity. Includes strict comparison in the threshold f=12
case; no unverified charge premise is retained. -/
theorem actual_point_capacity_large (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (R : Plan B) (u : Finset (Spectral.Pt q)) (hu : u ∈ positive B)
    (hf2 : r q+2 ≤ (through B u).card) :
    localDeviation B u+pointIncoming B R u < pointCap q*excess B u := by
  let fN := pairExcess B u
  let f : ℝ := fN
  let rad : ℝ := r q
  let N : ℝ := rad^2/2
  let K := incomingCores B u
  let c := coreEnvelope B u
  let j := transferPortion B R u
  have hrad : 0 < rad := by dsimp [rad]; exact_mod_cast r_pos q
  have hN : 0 < N := by dsimp [N]; positivity
  have hfN : 2 ≤ fN := by dsimp [fN,pairExcess]; omega
  have hf : 2 ≤ f := by
    change (2:ℝ) ≤ (fN:ℝ)
    exact_mod_cast hfN
  have hcard : (through B u).card=r q+fN := by
    dsimp [fN,pairExcess]
    have hpos := (mem_filter.mp hu).2
    omega
  have hcastCard : ((through B u).card:ℝ)=rad+f := by
    rw [hcard]
    push_cast <;> rfl
  have hExc : excess B u=f := by
    unfold excess
    rw [hcastCard]
    change rad+f-rad=f
    ring
  have hD := Spectral.deviation_le hq B hB (through B u)
  rw [hcastCard] at hD
  change localDeviation B u ≤ rad*(rad+f)/2 at hD
  have hSplit := point_incoming_split B R u
  have hCore := core_portion_le_envelope B u
  have hInc : pointIncoming B R u ≤ c+j := by
    change pointIncoming B R u ≤ coreEnvelope B u+transferPortion B R u
    rw [hSplit]
    exact add_le_add_right hCore _
  have hjStrict := actual_transfer_bound hq B cover R u hu
  change j < N*(3*(f+1)/13) at hjStrict
  have hjNorm : j/N < 3*(f+1)/13 := by
    apply (div_lt_iff₀ hN).2
    simpa [mul_comm] using hjStrict
  have hCC := incoming_core_counts hq B hB cover u hu
  have hCoreBound := core_envelope_bound hq B hB cover u
  change c ≤ (K.card:ℝ)*N at hCoreBound
  have hCases : c/N=0 ∨
      (f=2 ∧ c/N < 1 ∧ j/N=0) ∨
      (3 ≤ f ∧ c/N < 1) ∨
      (12 ≤ f ∧ c/N ≤ 8) := by
    by_cases hc0 : K.card=0
    · left
      have hK : K=∅ := card_eq_zero.mp hc0
      change coreEnvelope B u/N=0
      unfold coreEnvelope
      rw [show incomingCores B u=∅ from hK]
      simp
    · have hKne : K.Nonempty := card_pos.mp (by omega)
      by_cases hc1 : K.card=1
      · have hcStrict := core_envelope_strict hq B hB cover u hKne
        change c < (K.card:ℝ)*N at hcStrict
        rw [hc1] at hcStrict
        norm_num at hcStrict
        have hcNorm : c/N < 1 := by
          apply (div_lt_iff₀ hN).2
          simpa using hcStrict
        by_cases hf_eq : fN=2
        · right; left
          have hT0 := no_transfer_with_core hq B hB cover R u hu
            (show pairExcess B u ≤ 2 from by change fN ≤ 2; omega) hKne
          refine ⟨?_,hcNorm,?_⟩
          · change (fN:ℝ) = 2
            exact_mod_cast hf_eq
          · change transferPortion B R u/N=0
            simp [transferPortion,hT0]
        · right; right; left
          refine ⟨?_,hcNorm⟩
          change (3:ℝ) ≤ (fN:ℝ)
          exact_mod_cast (show 3 ≤ fN by omega)
      · right; right; right
        have hc2 : 2 ≤ K.card := by omega
        have hf12 := hCC.2 hc2
        have hcR : (K.card:ℝ) ≤ 8 := by exact_mod_cast hCC.1
        have hcNorm : c/N ≤ 8 := (div_le_iff₀ hN).2
          (hCoreBound.trans (mul_le_mul_of_nonneg_right hcR hN.le))
        refine ⟨?_,hcNorm⟩
        change (12:ℝ) ≤ (pairExcess B u:ℝ)
        exact_mod_cast hf12
  have hNorm := Allocation.large_f_capacity_normalized hf hjNorm hCases
  have hSum : c+j < N*(f-1) := by
    have hEq : c/N+j/N=(c+j)/N := by ring
    rw [hEq] at hNorm
    have h := (div_lt_iff₀ hN).mp hNorm
    simpa [mul_comm] using h
  have hTarget : rad*(rad+f)/2+N*(f-1)=pointCap q*f := by
    unfold pointCap
    change rad*(rad+f)/2+N*(f-1)=rad*(rad+1)/2*f
    dsimp [N]
    ring
  rw [hExc,←hTarget]
  exact (add_le_add hD hInc).trans_lt (add_lt_add_left hSum _)

/-- Unit excess recipients: no incoming charge, one containing core, or
the confined noncore witness branch. These exhaust every actual plan. -/
theorem actual_point_capacity_unit (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (R : Plan B) (u : Finset (Spectral.Pt q)) (hu : u ∈ positive B)
    (hunit : (through B u).card=r q+1) :
    localDeviation B u+pointIncoming B R u ≤ pointCap q*excess B u := by
  let K := incomingCores B u
  let T := transferSources B R u
  have huc : u.card=2 := (mem_powersetCard.mp (mem_filter.mp hu).1).2
  have hExc : excess B u=1 := by
    unfold excess
    rw [hunit,Nat.cast_add,Nat.cast_one]
    ring
  have hf : pairExcess B u=1 := by unfold pairExcess; omega
  have hSplit := point_incoming_split B R u
  have hCore := core_portion_le_envelope B u
  rw [hExc,mul_one,hSplit]
  have hInc : corePortion B u+transferPortion B R u ≤ 
      coreEnvelope B u+transferPortion B R u := add_le_add_right hCore _
  apply le_trans (add_le_add_left hInc _)
  by_cases hK : K=∅
  · have hCore0 : coreEnvelope B u=0 := by unfold coreEnvelope; rw [show incomingCores B u=∅ from hK]; simp
    rw [hCore0,zero_add]
    by_cases hT : T=∅
    · have hT0 : transferPortion B R u=0 := by unfold transferPortion; rw [show transferSources B R u=∅ from hT]; simp
      rw [hT0,add_zero]
      have hD := Spectral.deviation_le hq B hB (through B u)
      rw [hunit,Nat.cast_add,Nat.cast_one] at hD
      exact hD
    · exact (actual_unit_transfer_capacity hq B hB cover R u hunit
        (nonempty_iff_ne_empty.mpr hT)).le
  · have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr hK
    obtain ⟨C,hC⟩ := hKne
    have hCC := incoming_core_counts hq B hB cover u hu
    have hKc : K.card ≤ 1 := by
      by_contra! hn
      have hk2 : 2 ≤ K.card := by omega
      have h12 := hCC.2 hk2
      omega
    have hKsingle : K={C} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hC)
      simpa using hKc
    have hT0 := no_transfer_with_core hq B hB cover R u hu (show pairExcess B u ≤ 2 by omega) ⟨C,hC⟩
    have hTzero : transferPortion B R u=0 := by simp [transferPortion,hT0]
    obtain ⟨p,hp,hpC,hCard,hCommon,hPos,hd⟩ := incoming_core_data B u C hC
    obtain ⟨hdB,hMin,hTail,hOut⟩ := incoming_core_geometry hq B hB cover u C hC
    have hRS : u ⊆ Allocation.commonPoints B C :=
      (mem_powersetCard.mp (mem_filter.mp hPos).1).1
    have hBound := Compression.containing_core_unit_capacity hq B hB C (through B u) u
      hCard hCommon huc hRS rfl hunit (incoming_core_subset B u C hC) hdB hMin hTail
    rw [hTzero,add_zero]
    unfold coreEnvelope
    rw [show incomingCores B u={C} from hKsingle,sum_singleton]
    exact hBound

theorem actual_point_capacity (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (R : Plan B) :
    (∀ u ∈ positive B,localDeviation B u+pointIncoming B R u ≤ pointCap q*excess B u) ∧
    (∀ u ∈ positive B,r q+2 ≤ (through B u).card → 
      localDeviation B u+pointIncoming B R u < pointCap q*excess B u) := by
  refine ⟨?_,fun u hu hf=>actual_point_capacity_large hq B hB cover R u hu hf⟩
  intro u hu
  have hpos := (mem_filter.mp hu).2
  by_cases he : (through B u).card=r q+1
  · exact actual_point_capacity_unit hq B hB cover R u hu he
  · exact (actual_point_capacity_large hq B hB cover R u hu (by omega)).le

#print axioms actual_point_capacity
end
end DotLean003.FinalAllocation
