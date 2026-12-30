import DotLean001.ActualLineABWitnessFacts
open Finset
open scoped BigOperators
namespace DotLean001

noncomputable def coreChargeSources (B : Family b) (P : Finset Point) : Finset (Finset Point) := by
  classical
  exact (tightPointPairs B).filter (fun T=>actualTightProfile B T∈coreProfiles ∧
      P∈pointChargeTargets B T)

noncomputable def aChargeSources (B : Family b) (P : Finset Point) : Finset (Finset Point) := by
  classical
  exact (tightPointPairs B).filter (fun T=>actualTightProfile B T∈typeAProfiles ∧
      P∈pointChargeTargets B T)

noncomputable def bChargeSources (B : Family b) (P : Finset Point) : Finset (Finset Point) := by
  classical
  exact (tightPointPairs B).filter (fun T=>actualTightProfile B T=[9,7,5,1] ∧
      ¬hasTightSecondNeighbor B T ∧ P∈pointChargeTargets B T)

theorem point_charge_matrix_split (B : Family b) (P : Finset Point) :
    actualPointCharge B P=
      (∑ T∈coreChargeSources B P,pointChargeMatrix B T P)+
      (∑ T∈aChargeSources B P,pointChargeMatrix B T P)+
      (∑ T∈bChargeSources B P,pointChargeMatrix B T P) := by
  classical
  unfold actualPointCharge coreChargeSources aChargeSources bChargeSources
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro T ht
  have hdis : ∀ p∈coreProfiles,p∉typeAProfiles ∧ p≠[9,7,5,1] := by decide
  have hdis' : ∀ p∈typeAProfiles,p≠[9,7,5,1] := by decide
  by_cases hc : actualTightProfile B T∈coreProfiles
  · have ha := (hdis _ hc).1
    have hb := (hdis _ hc).2
    by_cases hp : P∈pointChargeTargets B T <;> simp [hc,ha,hb,hp,pointChargeMatrix]
  · by_cases ha : actualTightProfile B T∈typeAProfiles
    · have hb := hdis' _ ha
      by_cases hp : P∈pointChargeTargets B T <;> simp [hc,ha,hb,hp,pointChargeMatrix]
    · by_cases hb : actualTightProfile B T=[9,7,5,1] ∧ ¬hasTightSecondNeighbor B T
      · by_cases hp : P∈pointChargeTargets B T <;> simp [hc,ha,hb.1,hb.2,hp,pointChargeMatrix,coreProfiles,typeAProfiles]
      · have hp : P∉pointChargeTargets B T := by simp [pointChargeTargets,hc,ha,hb]
        simp [hc,ha,hp,pointChargeMatrix]

theorem core_matrix_group_bound (B : Family 120) (h : IsCovering B) (P : Finset Point) :
    let F := (coreChargeSources B P).image (through B)
    (∀ Q∈F,IsActualCore B Q ∧ P⊆commonCorePoints B Q) ∧
    (∑ T∈coreChargeSources B P,pointChargeMatrix B T P)≤
      ∑ Q∈F,26*(6-((corePositivePairs B Q).card:ℝ))/((corePositivePairs B Q).card:ℝ) := by
  classical
  let G := coreChargeSources B P
  let F := G.image (through B)
  let fiber := fun Q : Finset (Fin 120)=>G.filter (fun T=>through B T=Q)
  have hG (T : Finset Point) (hT : T∈G) :
      T.card=2 ∧ (through B T).card=13 ∧ actualTightProfile B T∈coreProfiles ∧
        P∈corePositivePairs B (through B T) := by
    obtain ⟨hm,hc,hp⟩ := mem_filter.mp hT
    have ht := mem_filter.mp hm
    exact ⟨(all_pair_mem T).mp ht.1,ht.2,hc,by simpa [pointChargeTargets,hc] using hp⟩
  have hF (Q : Finset (Fin 120)) (hQ : Q∈F) : IsActualCore B Q ∧ P⊆commonCorePoints B Q := by
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hQ
    obtain ⟨hc,ht,hprof,hP⟩ := hG T hT
    exact ⟨⟨T,hc,rfl,ht,hprof⟩,(mem_powersetCard.mp (mem_filter.mp hP).1).1⟩
  have hpart : F.biUnion fiber=G := by
    ext T
    constructor
    · intro ht
      obtain ⟨Q,hQ,hT⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp hT).1
    · intro ht
      exact mem_biUnion.mpr ⟨through B T,mem_image.mpr ⟨T,ht,rfl⟩,mem_filter.mpr ⟨ht,rfl⟩⟩
  have hdis : (↑F : Set (Finset (Fin 120))).PairwiseDisjoint fiber := by
    intro Q hQ R hR hne
    simp only [Function.onFun,disjoint_left]
    intro T hT hT'
    exact hne ((mem_filter.mp hT).2.symm.trans (mem_filter.mp hT').2)
  refine ⟨hF,?_⟩
  change (∑ T∈G,pointChargeMatrix B T P)≤_
  rw [←hpart,sum_biUnion hdis]
  apply sum_le_sum
  intro Q hQ
  let N := (corePositivePairs B Q).card
  have hQcore := (hF Q hQ).1
  have hcardC := (actual_core_card B Q hQcore).2
  have hPcore : P∈corePositivePairs B Q := by
    obtain ⟨T,hT,he⟩ := mem_image.mp hQ
    rw [←he]
    exact (hG T hT).2.2.2
  have hN : 0<N := card_pos.mpr ⟨P,hPcore⟩
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  have hpossub : corePositivePairs B Q⊆(commonCorePoints B Q).powersetCard 2 := filter_subset _ _
  have hsub : fiber Q⊆(commonCorePoints B Q).powersetCard 2\corePositivePairs B Q := by
    intro T hT
    obtain ⟨hTg,he⟩ := mem_filter.mp hT
    obtain ⟨hc,ht,hprof,hP⟩ := hG T hTg
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,?_⟩
    · intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro i hi
      rw [←he] at hi
      exact (mem_filter.mp hi).2 hx
    · intro hm
      have hpos := (mem_filter.mp hm).2
      omega
  have hc := card_le_card hsub
  rw [card_sdiff hpossub,card_powersetCard,hcardC] at hc
  norm_num at hc
  have hN6 : N≤6 := by
    have hc := card_le_card hpossub
    rw [card_powersetCard,hcardC] at hc
    exact hc
  have hcc : ((fiber Q).card:ℝ)≤6-(N:ℝ) := by
    have hcR : ((fiber Q).card:ℝ)≤((6-N:Nat):ℝ) := by exact_mod_cast hc
    rwa [Nat.cast_sub hN6,Nat.cast_ofNat] at hcR
  have hbound (T : Finset Point) (hT : T∈fiber Q) : pointChargeMatrix B T P≤26/(N:ℝ) := by
    obtain ⟨hTg,he⟩ := mem_filter.mp hT
    obtain ⟨hTc,ht,hprof,hP⟩ := hG T hTg
    unfold pointChargeMatrix pointChargeTargets
    rw [if_pos hprof,he,if_pos hPcore]
    have hD : orderedLinkDeviation B T≤26 := by
      have hd := actual_profile_moment_exact B h T hTc ht
      have hh : ∀ p∈coreProfiles,(Int.ofNat ((p.map (fun g : Nat => (g*g : Nat))).sum))-146≤26 := by decide
      rw [hd]
      exact hh _ hprof
    have hh : requiredPointOutgoing B T≤26 := by
      unfold requiredPointOutgoing
      split
      · rw [if_pos (Or.inl hprof)]
        exact hD
      · omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) hNR.le
  have hsum := sum_le_sum hbound
  calc
    (∑ T∈fiber Q,pointChargeMatrix B T P)≤∑ _T∈fiber Q,(26/(N:ℝ)) := hsum
    _ = ((fiber Q).card:ℝ)*(26/(N:ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (6-(N:ℝ))*(26/(N:ℝ)) := mul_le_mul_of_nonneg_right hcc (by positivity)
    _ = _ := by dsimp [N]; ring

#print axioms point_charge_matrix_split
#print axioms core_matrix_group_bound
end DotLean001
