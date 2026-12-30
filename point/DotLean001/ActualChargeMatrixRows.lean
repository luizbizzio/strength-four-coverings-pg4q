import DotLean001.ActualChargeMatrix
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

theorem AB_target_shape (B : Family b) (S P : Finset Point) (k : ℕ)
    (hp : P∈ABTargets B S k) :
    ∃ w∉S,(linkSignature B S w).card=k ∧ ∃ x∈S,P=({x,w}:Finset Point) := by
  obtain ⟨w,hw,hp⟩ := mem_biUnion.mp hp
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  exact ⟨w,(mem_sdiff.mp (mem_filter.mp hw).1).2,(mem_filter.mp hw).2,x,hx,he.symm⟩

theorem actual_A_neighbor_positive (B : Family 120) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (hp : actualTightProfile B S∈typeAProfiles)
    (w : Point) (hw : w∉S) (hwc : (linkSignature B S w).card=12)
    (x : Point) (hx : x∈S) : 13<(through B ({x,w}:Finset Point)).card := by
  classical
  have h9 := (type_A_witness_counts _ hp).2
  obtain ⟨z,hz,hzc⟩ := actual_profile_part_witness B S 9 (by decide) h9
  have hzs := (mem_sdiff.mp hz).2
  have hzw : z≠w := by intro he; subst z; omega
  let T : Finset Point := {x,w}
  let C : Finset Point := insert z (insert w S)
  have htw : x≠w := by intro he; exact hw (he ▸ hx)
  have hT : T.card=2 := by simp [T,htw]
  have hz' : z∉insert w S := by simp [hzw,hzs]
  have hC : C.card=4 := by
    unfold C
    rw [card_insert_of_not_mem hz',card_insert_of_not_mem hw,hs]
  have hSC : S⊆C := Subset.trans (subset_insert w S) (subset_insert z _)
  have hTC : T⊆C := by
    intro t ht'
    have he : t=x ∨ t=w := by simpa [T] using ht'
    rcases he with rfl|rfl
    · exact hSC hx
    · simp [C]
  have hU : through B S∩through B T=linkSignature B S w := by
    ext i
    simp only [T,mem_inter,linkSignature,through,mem_filter,mem_univ,true_and,
      insert_subset_iff,singleton_subset_iff]
    constructor
    · rintro ⟨hS,hxB,hwB⟩; exact ⟨hwB,hS⟩
    · rintro ⟨hwB,hS⟩; exact ⟨hS,hS hx,hwB⟩
  have hfull : linkSignature B S z=through B S := by
    apply eq_of_subset_of_card_le (signature_subset B S z)
    omega
  have hCsub : ∀ i∈through B S∩through B T,C⊆B i := by
    intro i hi
    have hiS := (mem_inter.mp hi).1
    have hiT := (mem_inter.mp hi).2
    have hiZ : i∈linkSignature B S z := hfull.symm ▸ hiS
    have hSsub : S⊆B i := (mem_filter.mp hiS).2
    have hzB : z∈B i := (mem_filter.mp hiZ).2 (mem_insert_self _ _)
    have hwB : w∈B i := (mem_filter.mp hiT).2 (by simp [T])
    intro a ha
    change a∈insert z (insert w S) at ha
    simp only [mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact hzB
    · exact hwB
    · exact hSsub ha
  exact type_a_neighbor_positive B h S T C hs hT hC hSC hTC ht
    (by rw [hU]; exact hwc) hCsub

theorem actual_B_neighbor_positive (B : Family 120) (h : IsCovering B)
    (S : Finset Point) (hn : ¬hasTightSecondNeighbor B S)
    (w : Point) (hw : w∉S) (hwc : (linkSignature B S w).card=11)
    (x : Point) (hx : x∈S) : 13<(through B ({x,w}:Finset Point)).card := by
  have hne : x≠w := by intro he; exact hw (he ▸ hx)
  have hmin := pair_min B h ({x,w}:Finset Point) (by simp [hne])
  by_contra! hnot
  exact hn ⟨w,hw,hwc,x,hx,by omega⟩

theorem AB_target_positive_mem (B : Family b) (S P : Finset Point) (k : ℕ)
    (hpos : ∀ w∉S,(linkSignature B S w).card=k →
      ∀ x∈S,13<(through B ({x,w}:Finset Point)).card)
    (hp : P∈ABTargets B S k) : P∈positivePointPairs B := by
  obtain ⟨w,hw,hwc,x,hx,rfl⟩ := AB_target_shape B S P k hp
  have hne : x≠w := by intro he; exact hw (he ▸ hx)
  exact mem_filter.mpr ⟨(all_pair_mem _).mpr (by simp [hne]),hpos w hw hwc x hx⟩

theorem core_target_positive_mem (B : Family b) (Q : Finset (Fin b)) :
    corePositivePairs B Q⊆positivePointPairs B := by
  intro P hp
  obtain ⟨hpC,hpP⟩ := mem_filter.mp hp
  have hp2 := (mem_powersetCard.mp hpC).2
  exact mem_filter.mpr ⟨(all_pair_mem _).mpr hp2,hpP⟩

theorem actual_point_charge_targets_good (B : Family 120) (h : IsCovering B)
    (S : Finset Point) (hS : S∈tightPointPairs B) :
    pointChargeTargets B S⊆positivePointPairs B ∧
    (requiredPointOutgoing B S≠0 → (pointChargeTargets B S).Nonempty) := by
  classical
  have hs : S.card=2 := (all_pair_mem _).mp (mem_filter.mp hS).1
  have ht := (mem_filter.mp hS).2
  by_cases hC : actualTightProfile B S∈coreProfiles
  · have hQ : IsActualCore B (through B S) := ⟨S,hs,rfl,ht,hC⟩
    have hTar : pointChargeTargets B S=corePositivePairs B (through B S) := by
      simp [pointChargeTargets,hC]
    rw [hTar]
    refine ⟨core_target_positive_mem B _,fun _=>?_⟩
    obtain ⟨P,hp2,hpS,hpPos⟩ := actual_core_positive_pair B h _ hQ
    exact ⟨P,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hpS,hp2⟩,hpPos⟩⟩
  · by_cases hA : actualTightProfile B S∈typeAProfiles
    · have hTar : pointChargeTargets B S=ABTargets B S 12 := by
        simp [pointChargeTargets,hC,hA]
      rw [hTar]
      have hwc : (ABTargetWitnesses B S 12).card=1 := by
        exact (target_witness_card B S 8 (by decide)).trans (type_A_witness_counts _ hA).1
      have htc := (AB_targets_two B S 12 hs hwc).1
      exact ⟨fun P hP=>AB_target_positive_mem B S P 12
          (fun w hw hc x hx=>actual_A_neighbor_positive B h S hs ht hA w hw hc x hx) hP,
        fun _=>card_pos.mp (by omega)⟩
    · by_cases hB : actualTightProfile B S=[9,7,5,1] ∧ ¬hasTightSecondNeighbor B S
      · have hTar : pointChargeTargets B S=ABTargets B S 11 := by
          unfold pointChargeTargets
          rw [if_neg hC,if_neg hA,if_pos hB]
        rw [hTar]
        have hwc : (ABTargetWitnesses B S 11).card=1 := by
          rw [target_witness_card B S 7 (by decide),hB.1] <;> decide
        have htc := (AB_targets_two B S 11 hs hwc).1
        exact ⟨fun P hP=>AB_target_positive_mem B S P 11
          (fun w hw hc x hx=>actual_B_neighbor_positive B h S hB.2 w hw hc x hx) hP,
          fun _=>card_pos.mp (by omega)⟩
      · have hTar : pointChargeTargets B S=∅ := by
          simp [pointChargeTargets,hC,hA,hB]
        have hZ : requiredPointOutgoing B S=0 := by
          simp [requiredPointOutgoing,hC,hA,hB]
        simp [hTar,hZ]

theorem actual_point_charge_conservation (B : Family 120) (h : IsCovering B) :
    (∑ S∈tightPointPairs B,(requiredPointOutgoing B S:ℝ))=
      ∑ P∈positivePointPairs B,actualPointCharge B P :=
  point_charge_conservation B (fun S hS=>(actual_point_charge_targets_good B h S hS).1)
    (fun S hS=>(actual_point_charge_targets_good B h S hS).2)

#print axioms actual_point_charge_conservation
end DotLean001
