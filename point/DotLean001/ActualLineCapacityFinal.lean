import DotLean001.ActualLineMatrixAB
import DotLean001.GlobalActualClosure
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

theorem actual_point_positive_capacity (B : Family 120) (h : IsCovering B)
    (hplane : ∀ T : Finset Point,T.card=2 → (through B T).card=13 →
      0≤ orderedLinkDeviation B T →
      ∃ e : (↥(through B T)) ≃ PLabel,smallSignatureFamily B T e=planeSet)
    (a b' : Point) (hab : a≠b')
    (hpos : 13<(through B ({a,b'}:Finset Point)).card) :
    let P : Finset Point := {a,b'}
    let f := pointPairExcess B P
    (orderedLinkDeviation B P:ℝ)+actualPointCharge B P≤
      182*(f:ℝ)-8*(f:ℝ)*((f:ℝ)-1) ∧
    (2≤ f → (orderedLinkDeviation B P:ℝ)+actualPointCharge B P<
      182*(f:ℝ)-8*(f:ℝ)*((f:ℝ)-1)) := by
  classical
  let P : Finset Point := {a,b'}
  let F := (coreChargeSources B P).image (through B)
  let GA := aChargeSources B P
  let GB := bChargeSources B P
  let cF := fun Q : Finset (Fin 120)=>26*(6-((corePositivePairs B Q).card:ℝ))/((corePositivePairs B Q).card:ℝ)
  obtain ⟨hF,hFC⟩ := core_matrix_group_bound B h P
  have ha (T : Finset Point) (hT : T∈GA) :
      T.card=2 ∧ (through B T).card=13 ∧ actualTightProfile B T∈typeAProfiles ∧
        P∈ABTargets B T 12 := by
    obtain ⟨ht,hA,hP⟩ := mem_filter.mp hT
    have hc : actualTightProfile B T∉coreProfiles := by
      have hh : ∀ p∈typeAProfiles,p∉coreProfiles := by decide
      exact hh _ hA
    exact ⟨(all_pair_mem _).mp (mem_filter.mp ht).1,(mem_filter.mp ht).2,hA,
      by simpa [pointChargeTargets,hc,hA] using hP⟩
  have hb (T : Finset Point) (hT : T∈GB) :
      T.card=2 ∧ (through B T).card=13 ∧ actualTightProfile B T=[9,7,5,1] ∧
      ¬hasTightSecondNeighbor B T ∧ P∈ABTargets B T 11 := by
    obtain ⟨ht,hB,hn,hP⟩ := mem_filter.mp hT
    exact ⟨(all_pair_mem _).mp (mem_filter.mp ht).1,(mem_filter.mp ht).2,hB,hn,
      by simpa [pointChargeTargets,hB,hn,coreProfiles,typeAProfiles] using hP⟩
  have hshapeA (T : Finset Point) (hT : T∈GA) :
      ∃ y,ABChargeSource B a b' y 12 ∧
        ((T={a,y} ∧ 13<(through B ({b',y}:Finset Point)).card ∧ (linkSignature B T b').card=12) ∨
         (T={b',y} ∧ 13<(through B ({a,y}:Finset Point)).card ∧ (linkSignature B T a).card=12)) := by
    obtain ⟨htc,htt,hA,hP⟩ := ha T hT
    exact AB_source_from_shape_strong B h a b' hab T htc htt 12 hP
      (fun w hw hwc x hx=>actual_A_neighbor_positive B h T htc htt hA w hw hwc x hx)
  have hshapeB (T : Finset Point) (hT : T∈GB) :
      ∃ y,ABChargeSource B a b' y 11 ∧
        ((T={a,y} ∧ 13<(through B ({b',y}:Finset Point)).card ∧ (linkSignature B T b').card=11) ∨
         (T={b',y} ∧ 13<(through B ({a,y}:Finset Point)).card ∧ (linkSignature B T a).card=11)) := by
    obtain ⟨htc,htt,hB,hn,hP⟩ := hb T hT
    exact AB_source_from_shape_strong B h a b' hab T htc htt 11 hP
      (fun w hw hwc x hx=>actual_B_neighbor_positive B h T hn w hw hwc x hx)
  obtain ⟨A,hAc,hAs,hAw⟩ := AB_matrix_source_group B a b' 12 GA (fun T hT=>(ha T hT).2.1) hshapeA
  obtain ⟨C,hCc,hCs,hCw⟩ := AB_matrix_source_group B a b' 11 GB (fun T hT=>(hb T hT).2.1) hshapeB
  have hAmat (T : Finset Point) (hT : T∈GA) : pointChargeMatrix B T P≤8 := by
    obtain ⟨htc,htt,hA,hP⟩ := ha T hT
    have hc : actualTightProfile B T∉coreProfiles := by
      have hh : ∀ p∈typeAProfiles,p∉coreProfiles := by decide
      exact hh _ hA
    have htar : pointChargeTargets B T=ABTargets B T 12 := by simp [pointChargeTargets,hc,hA]
    have hd := actual_profile_moment_exact B h T htc htt
    have hnum : orderedLinkDeviation B T≤16 := by
      have hh : ∀ p∈typeAProfiles,(Int.ofNat ((p.map (fun g : Nat => (g*g : Nat))).sum))-146≤16 := by decide
      rw [hd]
      exact hh _ hA
    have ho : requiredPointOutgoing B T≤16 := by
      unfold requiredPointOutgoing
      split
      · rw [if_pos (Or.inr hA)]
        exact hnum
      · omega
    unfold pointChargeMatrix
    rw [htar,if_pos hP,AB_target_card_A B T htc hA]
    have hOR : (requiredPointOutgoing B T:ℝ)≤16 := by exact_mod_cast ho
    norm_num
    linarith
  have hBmat (T : Finset Point) (hT : T∈GB) : pointChargeMatrix B T P≤1 := by
    obtain ⟨htc,htt,hB,hn,hP⟩ := hb T hT
    have htar : pointChargeTargets B T=ABTargets B T 11 := by simp [pointChargeTargets,hB,hn,coreProfiles,typeAProfiles]
    have ho : requiredPointOutgoing B T≤2 := by
      by_cases hd : 0≤ orderedLinkDeviation B T <;>
        simp [requiredPointOutgoing,hB,hn,coreProfiles,typeAProfiles,htt,hd]
    unfold pointChargeMatrix
    rw [htar,if_pos hP,AB_target_card_B B T htc hB]
    have hOR : (requiredPointOutgoing B T:ℝ)≤2 := by exact_mod_cast ho
    norm_num
    linarith
  have hAcharge : (∑ T∈GA,pointChargeMatrix B T P)≤∑ _y∈A,(8:ℝ) := by
    have hs := sum_le_sum hAmat
    simpa [hAc] using hs
  have hBcharge : (∑ T∈GB,pointChargeMatrix B T P)≤∑ _y∈C,(1:ℝ) := by
    have hs := sum_le_sum hBmat
    simpa [hCc] using hs
  have hswap : ({b',a}:Finset Point)=P := by ext v; simp [P,or_comm]
  have hAswap : ∀ y∈A,ABChargeSource B b' a y 12 := by
    intro y hy
    obtain ⟨h1,h2,h3,h4⟩ := hAs y hy
    exact ⟨h1.symm,h3,h2,h4.symm⟩
  have hAone : (through B P).card=14 → A.Nonempty →
      A.card≤2 ∧ orderedLinkDeviation B P<156 := by
    intro h14 hne
    obtain ⟨y,hy⟩ := hne
    obtain ⟨T,hT,hshape⟩ := hAw y hy
    obtain ⟨_,hya,hyb,_⟩ := hAs y hy
    obtain ⟨htc,htt,hA,hmem⟩ := ha T hT
    rcases hshape with ⟨he,hsize⟩|⟨he,hsize⟩
    · rw [he] at htt hA hsize
      exact actual_AB_witness_compression_A B h a b' y hab hya.symm hyb.symm h14 htt hA hsize A hAs
    · rw [he] at htt hA hsize
      have hh := actual_AB_witness_compression_A B h b' a y hab.symm hyb.symm hya.symm
        (by rwa [hswap]) htt hA hsize A hAswap
      simpa [hswap] using hh
  have hBone : (through B P).card=14 → C.Nonempty → orderedLinkDeviation B P<176 := by
    intro h14 hne
    obtain ⟨y,hy⟩ := hne
    obtain ⟨T,hT,hshape⟩ := hCw y hy
    obtain ⟨_,hya,hyb,_⟩ := hCs y hy
    obtain ⟨htc,htt,hB,hn,hmem⟩ := hb T hT
    have hd := actual_profile_moment_exact B h T htc htt
    rw [hB] at hd
    norm_num at hd
    obtain ⟨e,hcan⟩ := hplane T htc htt (by omega)
    have hmax := (actual_special_profile_9751 B h T htc htt e hcan hB).2
    have hmax' : ∀ q∈orderedPairs (through B T),orderedBlockDev B q≤1 := by
      rintro ⟨i,j⟩ hq
      obtain ⟨hi,hj,hne⟩ := (ordered_pair_mem (through B T) i j).mp hq
      exact hmax i hi j hj hne
    rcases hshape with ⟨he,hsize⟩|⟨he,hsize⟩
    · rw [he] at htt hB hsize hmax'
      exact actual_AB_witness_compression_B B h a b' y hab hya.symm hyb.symm h14 htt hB hsize hmax'
    · rw [he] at htt hB hsize hmax'
      have hh := actual_AB_witness_compression_B B h b' a y hab.symm hyb.symm hya.symm
        (by rwa [hswap]) htt hB hsize hmax'
      simpa [hswap] using hh
  have hbound := actual_positive_capacity_composed B h a b' hab hpos F hF cF
    (fun Q hQ=>le_rfl) A C (fun _=>8) (fun _=>1) hAs hCs
    (fun _ _=>le_rfl) (fun _ _=>le_rfl) hAone hBone
  have hJ := point_charge_matrix_split B P
  change actualPointCharge B P=(∑ T∈coreChargeSources B P,pointChargeMatrix B T P)+
    (∑ T∈GA,pointChargeMatrix B T P)+(∑ T∈GB,pointChargeMatrix B T P) at hJ
  change (∑ T∈coreChargeSources B P,pointChargeMatrix B T P)≤∑ Q∈F,cF Q at hFC
  dsimp only at hbound ⊢
  refine ⟨?_,?_⟩
  · linarith only [hJ,hFC,hAcharge,hBcharge,hbound.1]
  · intro hf
    have hh := hbound.2 hf
    linarith only [hJ,hFC,hAcharge,hBcharge,hh]

theorem actual_ordered_positive_capacity (B : Family 120) (h : IsCovering B)
    (hplane : ∀ T : Finset Point,T.card=2 → (through B T).card=13 →
      0≤ orderedLinkDeviation B T →
      ∃ e : (↥(through B T)) ≃ PLabel,smallSignatureFamily B T e=planeSet)
    (p : Point×Point) (hp : p∈orderedPairs (univ : Finset Point)) (hpos : 0<ordPointExcess B p) :
    let J := actualOrderedPointCharge B p
    (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)+J≤
      182*(ordPointExcess B p:ℝ)-8*twiceTriR (ordPointExcess B p) ∧
    (2≤ ordPointExcess B p →
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)+J<
      182*(ordPointExcess B p:ℝ)-8*twiceTriR (ordPointExcess B p)) := by
  have hne : p.1≠p.2 := ordered_pair_distinct_generic (univ : Finset Point) p hp
  have hf := ordPointExcess B p
  have hpos' : 13<(through B ({p.1,p.2}:Finset Point)).card := by
    unfold ordPointExcess at hpos
    rw [if_neg hne] at hpos
    omega
  have hfe : ((pointPairExcess B ({p.1,p.2}:Finset Point):Nat):ℤ)=ordPointExcess B p := by
    unfold pointPairExcess ordPointExcess
    rw [if_neg hne,Nat.cast_sub (by omega : 13≤(through B ({p.1,p.2}:Finset Point)).card)]
    norm_num
  have hfeR : ((pointPairExcess B ({p.1,p.2}:Finset Point):Nat):ℝ)=(ordPointExcess B p:ℝ) := by exact_mod_cast hfe
  have hcap := actual_point_positive_capacity B h hplane p.1 p.2 hne hpos'
  dsimp only at hcap ⊢
  rw [hfeR] at hcap
  unfold actualOrderedPointCharge twiceTriR
  refine ⟨?_,?_⟩
  · simpa only [mul_assoc] using hcap.1
  · intro hh
    simpa only [mul_assoc] using hcap.2 (by omega)

#print axioms actual_point_positive_capacity
#print axioms actual_ordered_positive_capacity
end DotLean001
