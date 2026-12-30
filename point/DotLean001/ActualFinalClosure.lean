import DotLean001.GlobalActualClosure
import DotLean001.ActualPlaneCanonical
import DotLean001.ActualLineCanonicalProfile
import DotLean001.ActualSpecialProfiles
import DotLean001.ActualLineFinalCapacity
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

theorem actual_all_tight_are_core_if_no_negative (B : Family 120) (h : IsCovering B)
    (hblock : ∀ q : Fin 120×Fin 120,orderedBlockDev B q=0 ∨ orderedBlockDev B q=1) :
    ∀ S∈tightPointPairs B,actualTightProfile B S∈coreProfiles := by
  classical
  intro S hS
  have hs : S.card=2 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have ht : (through B S).card=13 := (mem_filter.mp hS).2
  have hterm (q : Fin 120×Fin 120) (hq : q∈orderedPairs (through B S)) :
      orderedBlockDev B q=((B q.1∩B q.2).card:ℤ)-13 := by
    unfold orderedBlockDev
    rcases q with ⟨i,j⟩
    have he := (ordered_pair_mem _ _ _).mp hq
    simp [he.2.2]
  have hd : 0≤orderedLinkDeviation B S := by
    unfold orderedLinkDeviation
    apply sum_nonneg
    intro q hq
    rw [←hterm q hq]
    rcases hblock q with hh|hh <;> simp [hh]
  have he0 : lineOrderedNegativeEnergy B (through B S)=0 := by
    unfold lineOrderedNegativeEnergy
    apply sum_eq_zero
    intro q hq
    rcases hblock q with hh|hh <;> simp [hh]
  obtain ⟨e,hcanon⟩ := actual_tight_link_canonical B h S hs ht hd
  have hocc := canonical_lines_actual_occurrences B S e hcanon
  rcases actual_canonical_surviving_classes B h S hs ht hd e hocc with hc|ha|ho|hp
  · exact hc
  · exfalso
    have hn : ∀ p∈typeAProfiles, 4 ≤ minThreeLines p := by decide
    have hl := actual_canonical_three_lower B h S hs ht e hocc
    have hu := (actual_canonical_line_bounds B h S hs e hocc).2
    have hh := hn _ ha
    omega
  · exfalso
    have hh := (actual_canonical_ordinary_energy_bound B h S hs ht hd e hocc ho).2
    omega
  · exfalso
    have hcases : ∀ p∈specialProfiles, p=[9,7,5,1] ∨ p=[9,6,6,1] ∨ p=[8,8,5,1] := by decide
    rcases hcases _ hp with h1|h2|h3
    · have hh := (actual_special_profile_9751 B h S hs ht e hcanon h1).1
      omega
    · have hh := (actual_special_profile_9661 B h S hs ht e hcanon h2).1
      rcases hh with hh|hh <;> omega
    · have hh := (actual_special_profile_8851 B h S hs ht e hcanon h3).1
      omega

theorem actual_positive_excess_one_from_ordered (B : Family 120)
    (hf : ∀ p∈orderedPairs (univ : Finset Point),ordPointExcess B p=0 ∨ ordPointExcess B p=1) :
    ∀ S∈positivePointPairs B,(through B S).card=14 := by
  intro S hS
  have hs := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have hp := (mem_filter.mp hS).2
  obtain ⟨x,y,hxy,hEq⟩ := Finset.card_eq_two.mp hs
  subst S
  have hq : (x,y)∈orderedPairs (univ : Finset Point) := by simp [ordered_pair_mem,hxy]
  have h1 : ordPointExcess B (x,y)=0 ∨ ordPointExcess B (x,y)=1 := hf (x,y) hq
  simp [ordPointExcess,hxy] at h1
  omega

-- Conditional final closure: only the actual allocation inequalities remain.
theorem no_120_covering_from_charge (B : Family 120) (h : IsCovering B)
    (J : Point×Point→ℝ)
    (halloc :
      (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
        (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)) ≤
      (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),J p)+
        ∑ q : Fin 120×Fin 120,(34+(orderedBlockDev B q:ℝ))*twiceTriR (orderedBlockDev B q))
    (hcap : ∀ p∈orderedPairs (univ : Finset Point),0<ordPointExcess B p →
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)+J p ≤
      182*(ordPointExcess B p:ℝ)-8*twiceTriR (ordPointExcess B p))
    (hstrict : ∀ p∈orderedPairs (univ : Finset Point),2≤ordPointExcess B p →
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)+J p <
      182*(ordPointExcess B p:ℝ)-8*twiceTriR (ordPointExcess B p)) : False := by
  obtain ⟨hf,hd⟩ := actual_charge_forces_all_deviations B h J halloc hcap hstrict
  exact final_capacity_contradiction B h (actual_positive_excess_one_from_ordered B hf)
    (actual_all_tight_are_core_if_no_negative B h hd)
#print axioms no_120_covering_from_charge
end DotLean001
