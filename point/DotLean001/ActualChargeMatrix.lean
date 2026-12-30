import DotLean001.ActualChargeLocalSplit
import DotLean001.ActualLineCoreVertices
import DotLean001.ActualLineCorePositive
import DotLean001.ActualLineABCharges
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

abbrev allPointPairs : Finset (Finset Point) := pointPairSet

def ABTargetWitnesses (B : Family b) (S : Finset Point) (k : ℕ) : Finset Point :=
  (univ\S).filter (fun z=>(linkSignature B S z).card=k)

def ABTargets (B : Family b) (S : Finset Point) (k : ℕ) : Finset (Finset Point) :=
  (ABTargetWitnesses B S k).biUnion (fun w=>S.image (fun x=>({x,w}:Finset Point)))

noncomputable def pointChargeTargets (B : Family b) (S : Finset Point) : Finset (Finset Point) := by
  classical
  exact if actualTightProfile B S ∈ coreProfiles then corePositivePairs B (through B S)
    else if actualTightProfile B S ∈ typeAProfiles then ABTargets B S 12
    else if actualTightProfile B S=[9,7,5,1] ∧ ¬hasTightSecondNeighbor B S then ABTargets B S 11
    else ∅

-- Twice the manuscript's per-unordered-source charge. The target set is
-- precisely the intended set of positive destinations. No target capping
-- is hidden in the definition.
noncomputable def pointChargeMatrix (B : Family b) (S P : Finset Point) : ℝ := by
  classical
  exact if P∈pointChargeTargets B S then
    (requiredPointOutgoing B S:ℝ)/((pointChargeTargets B S).card:ℝ) else 0

noncomputable def actualPointCharge (B : Family b) (P : Finset Point) : ℝ :=
  ∑ S∈tightPointPairs B,pointChargeMatrix B S P

noncomputable def actualOrderedPointCharge (B : Family b) (p : Point×Point) : ℝ :=
  actualPointCharge B ({p.1,p.2}:Finset Point)

theorem all_pair_mem (S : Finset Point) : S∈allPointPairs ↔ S.card=2 := by
  simp [allPointPairs,pointPairSet,mem_powersetCard]

theorem target_witness_card (B : Family b) (S : Finset Point) (g : ℕ)
    (hg : 0<g) : (ABTargetWitnesses B S (4+g)).card=(actualTightProfile B S).count g :=
  (actual_profile_count_size B S g hg).symm

theorem type_A_witness_counts (p : List Nat) (hp : p∈typeAProfiles) :
    p.count 8=1 ∧ 9∈p := by
  have hh : ∀ p∈typeAProfiles,p.count 8=1 ∧ 9∈p := by decide
  exact hh p hp

theorem AB_targets_two (B : Family b) (S : Finset Point) (k : ℕ)
    (hs : S.card=2) (hw : (ABTargetWitnesses B S k).card=1) :
    (ABTargets B S k).card=2 ∧
    ∃ w∉S,(linkSignature B S w).card=k ∧
      ABTargets B S k=S.image (fun x=>({x,w}:Finset Point)) := by
  classical
  obtain ⟨w,he⟩ := card_eq_one.mp hw
  have hwm : w∈ABTargetWitnesses B S k := by rw [he]; simp
  obtain ⟨hwU,hk⟩ := mem_filter.mp hwm
  have hws := (mem_sdiff.mp hwU).2
  have ht : ABTargets B S k=S.image (fun x=>({x,w}:Finset Point)) := by
    simp [ABTargets,he]
  refine ⟨?_,w,hws,hk,ht⟩
  rw [ht,card_image_of_injOn]
  · exact hs
  · intro x hx y hy hxy
    change ({x,w}:Finset Point)=({y,w}:Finset Point) at hxy
    have h1 : x∈({y,w}:Finset Point) := by rw [←hxy]; simp
    rcases (by simpa using h1 : x=y ∨ x=w) with heq|heq
    · exact heq
    · exact (hws (heq ▸ hx)).elim

theorem sum_point_charge_row (B : Family b) (S : Finset Point)
    (hsub : pointChargeTargets B S⊆positivePointPairs B)
    (hnonzero : requiredPointOutgoing B S≠0 → (pointChargeTargets B S).Nonempty) :
    (∑ P∈positivePointPairs B,pointChargeMatrix B S P)=(requiredPointOutgoing B S:ℝ) := by
  classical
  by_cases hzero : requiredPointOutgoing B S=0
  · simp [pointChargeMatrix,hzero]
  · have hne := hnonzero hzero
    have hc : ((pointChargeTargets B S).card:ℝ)≠0 := by
      have hcn : 0<(pointChargeTargets B S).card := card_pos.mpr hne
      have hcr : (0:ℝ)<((pointChargeTargets B S).card:ℝ) := by exact_mod_cast hcn
      exact ne_of_gt hcr
    have hf : (positivePointPairs B).filter (fun P=>P∈pointChargeTargets B S)=pointChargeTargets B S := by
      ext P
      simp only [mem_filter]
      exact ⟨And.right,fun hp=>⟨hsub hp,hp⟩⟩
    unfold pointChargeMatrix
    rw [←sum_filter,hf]
    rw [sum_const,nsmul_eq_mul]
    field_simp [hc] <;> ring

-- Unordered-source/destination conservation is just finite sum symmetry.
theorem point_charge_conservation (B : Family b)
    (hsub : ∀ S∈tightPointPairs B,pointChargeTargets B S⊆positivePointPairs B)
    (hnonzero : ∀ S∈tightPointPairs B,requiredPointOutgoing B S≠0 → (pointChargeTargets B S).Nonempty) :
    (∑ S∈tightPointPairs B,(requiredPointOutgoing B S:ℝ))=
      ∑ P∈positivePointPairs B,actualPointCharge B P := by
  unfold actualPointCharge
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  exact (sum_point_charge_row B S (hsub S hS) (hnonzero S hS)).symm

theorem point_charge_matrix_nonneg (B : Family b) (S P : Finset Point) :
    0≤ pointChargeMatrix B S P := by
  classical
  unfold pointChargeMatrix
  split
  · exact div_nonneg (by exact_mod_cast required_point_outgoing_nonneg B S) (by positivity)
  · exact le_rfl

theorem point_charge_matrix_zero_not_target (B : Family b) (S P : Finset Point)
    (hP : P∉pointChargeTargets B S) : pointChargeMatrix B S P=0 := by
  classical
  simp [pointChargeMatrix,hP]

theorem point_charge_matrix_value_target (B : Family b) (S P : Finset Point)
    (hP : P∈pointChargeTargets B S) :
    pointChargeMatrix B S P=(requiredPointOutgoing B S:ℝ)/
      ((pointChargeTargets B S).card:ℝ) := by
  classical
  simp [pointChargeMatrix,hP]

#print axioms point_charge_matrix_nonneg
#print axioms point_charge_conservation
end DotLean001
