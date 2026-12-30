import DotLean001.ActualLineABCharges
import DotLean001.ActualLineCoreOneCharge
open Finset
open scoped BigOperators
namespace DotLean001

-- The finite cap table is applied to the actual charge sums; the remaining
-- data are the actual support sets of the allocation matrix.
theorem actual_positive_capacity_composed (B : Family 120) (h : IsCovering B)
    (a b' : Point) (hab : a≠b')
    (hpos : 13<(through B ({a,b'}:Finset Point)).card)
    (F : Finset (Finset (Fin 120)))
    (hF : ∀ Q∈F,IsActualCore B Q ∧ ({a,b'}:Finset Point)⊆commonCorePoints B Q)
    (cF : Finset (Fin 120)→ℝ)
    (hcF : ∀ Q∈F,cF Q≤26*(6-((corePositivePairs B Q).card:ℝ))/((corePositivePairs B Q).card:ℝ))
    (A C : Finset Point) (cA cB : Point→ℝ)
    (hA : ∀ y∈A,ABChargeSource B a b' y 12)
    (hC : ∀ y∈C,ABChargeSource B a b' y 11)
    (hcA : ∀ y∈A,cA y≤8) (hcB : ∀ y∈C,cB y≤1)
    (hAone : (through B ({a,b'}:Finset Point)).card=14 → A.Nonempty →
      A.card≤2 ∧ orderedLinkDeviation B ({a,b'}:Finset Point)<156)
    (hBone : (through B ({a,b'}:Finset Point)).card=14 → C.Nonempty →
      orderedLinkDeviation B ({a,b'}:Finset Point)<176) :
    let S : Finset Point := {a,b'}
    let f := pointPairExcess B S
    let J := (∑ Q∈F,cF Q)+(∑ y∈A,cA y)+(∑ y∈C,cB y)
    (orderedLinkDeviation B S:ℝ)+J≤182*(f:ℝ)-8*(f:ℝ)*((f:ℝ)-1) ∧
    (2≤ f → (orderedLinkDeviation B S:ℝ)+J<182*(f:ℝ)-8*(f:ℝ)*((f:ℝ)-1)) := by
  classical
  let S : Finset Point := {a,b'}
  change 13<(through B S).card at hpos
  have hs : S.card=2 := by simp [S,hab]
  obtain ⟨f,hfe,hf,h9,h8,h7⟩ := actual_positive_capacity_counts B h S hs hpos
  have hn : (through B S).card=f.val+13 := by
    rw [hfe]
    unfold pointPairExcess
    omega
  let JF := ∑ Q∈F,cF Q
  let JA := ∑ y∈A,cA y
  let JB := ∑ y∈C,cB y
  have h9c : cap9 f≤8 := by
    exact (show ∀ i : Fin 14,cap9 i≤8 by decide) f
  have h9R : ((highSignaturePoints B S 9).card:ℝ)≤ cap9 f := by exact_mod_cast h9
  have h8R : ((highSignaturePoints B S 8).card:ℝ)≤ cap8 f := by exact_mod_cast h8
  have h7R : ((highSignaturePoints B S 7).card:ℝ)≤ cap7 f := by exact_mod_cast h7
  have habcap := AB_charge_sum_bound B a b' A C hA hC cA cB hcA hcB
  have hAB : JA+JB≤8*(cap8 f:ℝ)+cap7 f := by
    change JA+JB≤8*((highSignaturePoints B S 8).card:ℝ)+((highSignaturePoints B S 7).card:ℝ) at habcap
    linarith
  have hFC : JF≤65*(cap9 f:ℝ) := by
    have hh := core_twice_charge_bound_all B h S hs hpos F hF (le_trans h9 h9c) cF hcF
    change JF≤_ at hh
    linarith
  have hsmallF (hf5 : f.val≤5) : JF≤130 :=
    core_twice_charge_bound_small_excess B h S hs hpos (by omega) F hF cF hcF
  have hexcl (hf2 : f.val≤2) (hFs : F.Nonempty) : A=∅ ∧ C=∅ := by
    obtain ⟨Q,hQ⟩ := hFs
    constructor <;> apply not_nonempty_iff_eq_empty.mp <;> intro hne
    · obtain ⟨y,hy⟩ := hne
      exact AB_charge_source_excludes_core B h a b' y 12 (hA y hy) (by decide) (by decide)
        Q (hF Q hQ).1 (hF Q hQ).2 (by change (through B S).card≤15; omega)
    · obtain ⟨y,hy⟩ := hne
      exact AB_charge_source_excludes_core B h a b' y 11 (hC y hy) (by decide) (by decide)
        Q (hF Q hQ).1 (hF Q hQ).2 (by change (through B S).card≤15; omega)
  by_cases hf2 : 2≤ f.val
  · have hcap : JF+JA+JB≤(twiceChargeCap f:ℝ) := by
      unfold twiceChargeCap
      by_cases hf_eq : f.val=2
      · rw [if_pos hf_eq,Nat.cast_max]
        by_cases hFs : F.Nonempty
        · obtain ⟨hAe,hCe⟩ := hexcl (by omega) hFs
          have hJA : JA=0 := by simp [JA,hAe]
          have hJB : JB=0 := by simp [JB,hCe]
          calc
            JF+JA+JB ≤ (130:ℝ) := by linarith [hsmallF (by omega)]
            _ ≤ _ := le_max_left _ _
        · have he := not_nonempty_iff_eq_empty.mp hFs
          have hJF : JF=0 := by simp [JF,he]
          calc
            JF+JA+JB ≤ ((8*cap8 f+cap7 f:Nat):ℝ) := by
              push_cast
              linarith
            _ ≤ _ := le_max_right _ _
      · rw [if_neg hf_eq]
        by_cases hf5 : f.val≤5
        · rw [if_pos hf5]
          push_cast
          linarith [hsmallF hf5]
        · rw [if_neg hf5]
          push_cast
          linarith
    have hh := actual_excess_ge_two_strict B h S hs f hfe hf2 (JF+JA+JB) hcap
    dsimp only
    change (orderedLinkDeviation B S:ℝ)+(JF+JA+JB)≤_ ∧ _
    rw [←hfe]
    constructor
    · linarith
    · intro _
      linarith
  · have hfone : f.val=1 := by omega
    have h14 : (through B S).card=14 := by omega
    have h8one : cap8 f=5 := by
      have he : f=(1:Fin 14) := Fin.ext hfone
      rw [he]
      decide
    have h7one : cap7 f=7 := by
      have he : f=(1:Fin 14) := Fin.ext hfone
      rw [he]
      decide
    have hB7 : JB≤7 := by
      have hsub : C⊆highSignaturePoints B S 7 :=
        fun y hy=>AB_charge_source_high B a b' y 11 (hC y hy)
      have hcc : (C.card:ℝ)≤7 := by
        have hh := le_trans (card_le_card hsub) h7
        rw [h7one] at hh
        exact_mod_cast hh
      have hsum : JB≤∑ _y∈C,(1:ℝ) := sum_le_sum hcB
      simp [nsmul_eq_mul] at hsum
      linarith
    have htotal : (orderedLinkDeviation B S:ℝ)+JF+JA+JB≤182 := by
      by_cases hFs : F.Nonempty
      · obtain ⟨Q,hQ⟩ := hFs
        obtain ⟨hAe,hCe⟩ := hexcl (by omega) ⟨Q,hQ⟩
        have hJA : JA=0 := by simp [JA,hAe]
        have hJB : JB=0 := by simp [JB,hCe]
        have he : F={Q} := by
          apply eq_of_subset_of_card_le
          · intro R hR
            have hh := actual_two_cores_excess_le_five B h R Q (hF R hR).1 (hF Q hQ).1 S
              (hF R hR).2 (hF Q hQ).2 (by omega)
            simp [hh]
          · simpa using (card_pos.mpr ⟨Q,hQ⟩ : 0<F.card)
        have hJF : JF=cF Q := by simp [JF,he]
        have hh := actual_core_excess_one_capacity B h Q (hF Q hQ).1 S hs (hF Q hQ).2 h14 _ (hcF Q hQ)
        linarith
      · have hFe := not_nonempty_iff_eq_empty.mp hFs
        have hJF : JF=0 := by simp [JF,hFe]
        by_cases hAs : A.Nonempty
        · obtain ⟨hAc,hD⟩ := hAone h14 hAs
          have hAcR : (A.card:ℝ)≤2 := by exact_mod_cast hAc
          have hsum : JA≤∑ _y∈A,(8:ℝ) := sum_le_sum hcA
          simp [nsmul_eq_mul] at hsum
          have hDR : (orderedLinkDeviation B S:ℝ)<156 := by exact_mod_cast hD
          linarith
        · have hAe := not_nonempty_iff_eq_empty.mp hAs
          have hJA : JA=0 := by simp [JA,hAe]
          by_cases hBs : C.Nonempty
          · have hD := hBone h14 hBs
            change orderedLinkDeviation B S<176 at hD
            have hD' : orderedLinkDeviation B S≤175 := by omega
            have hDR : (orderedLinkDeviation B S:ℝ)≤175 := by exact_mod_cast hD'
            linarith
          · have hCe := not_nonempty_iff_eq_empty.mp hBs
            have hJB : JB=0 := by simp [JB,hCe]
            have hD := actual_link_deviation_le B h S
            rw [h14] at hD
            norm_num at hD
            linarith
    dsimp only
    change (orderedLinkDeviation B S:ℝ)+(JF+JA+JB)≤_ ∧ _
    rw [←hfe,hfone]
    norm_num
    linarith only [htotal]
#print axioms actual_positive_capacity_composed
end DotLean001
