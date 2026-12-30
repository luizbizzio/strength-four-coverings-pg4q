import DotLean001.ActualLineLabels
import DotLean001.ActualProfileCounts
open Finset
open scoped BigOperators
namespace DotLean001

theorem canonical_labeled_choices (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel)
    (hocc : ∀ L∈planeSet,∃ z : Point,z∉S ∧ labeledSignature B S e z=L)
    (g : Nat) (z : Point) (hz : z∉S) (hg : (linkSignature B S z).card=4+g) :
    labeledSignature B S e z∈typedChoices g := by
  apply (typedChoices_iff g _).mpr
  refine ⟨(labeledSignature_card B S e z).trans hg,?_⟩
  intro L hL
  obtain ⟨w,hw,he⟩ := hocc L hL
  rw [←he]
  exact labeledSignature_meet B h S hs ht e w z hw hz

theorem actual_canonical_three_lower (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel)
    (hocc : ∀ L∈planeSet,∃ z : Point,z∉S ∧ labeledSignature B S e z=L) :
    minThreeLines (actualTightProfile B S)≤((actualThreeLines B (actualCanonicalLines B S e)).card:ℤ) := by
  have h6 (g : Nat) (hg : g=6 ∨ g=7) (hp : g∈actualTightProfile B S) :
      6≤(actualThreeLines B (actualCanonicalLines B S e)).card := by
    obtain ⟨z,hz,hsize⟩ := actual_profile_part_witness B S g (by omega) hp
    have hzS := (mem_sdiff.mp hz).2
    have hc := canonical_labeled_choices B h S hs ht e hocc g z hzS hsize
    have hh : 6≤(threeLines (labeledSignature B S e z)).card := by
      rcases hg with rfl|rfl
      · exact three_lines_6 _ hc
      · exact three_lines_7 _ hc
    exact le_trans hh (actual_canonical_three_transfer B S e z)
  have h8 (hp : 8∈actualTightProfile B S) :
      4≤(actualThreeLines B (actualCanonicalLines B S e)).card := by
    obtain ⟨z,hz,hsize⟩ := actual_profile_part_witness B S 8 (by decide) hp
    have hc := canonical_labeled_choices B h S hs ht e hocc 8 z (mem_sdiff.mp hz).2 hsize
    exact le_trans (three_lines_8 _ hc) (actual_canonical_three_transfer B S e z)
  unfold minThreeLines
  split
  next hp =>
    obtain hp|hp := hp
    · have hh := h6 7 (Or.inr rfl) hp
      exact_mod_cast hh
    · have hh := h6 6 (Or.inl rfl) hp
      exact_mod_cast hh
  next _ =>
    split
    next hp =>
      exact_mod_cast h8 hp
    next _ => exact Int.ofNat_zero_le _

theorem actual_canonical_surviving_classes (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) (hd : 0≤orderedLinkDeviation B S)
    (e : (↥(through B S)) ≃ PLabel)
    (hocc : ∀ L∈planeSet,∃ z : Point,z∉S ∧ labeledSignature B S e z=L) :
    actualTightProfile B S∈coreProfiles ∨
    actualTightProfile B S∈typeAProfiles ∨
    actualTightProfile B S∈ordinaryProfiles ∨
    actualTightProfile B S∈specialProfiles := by
  have hh := actual_canonical_line_bounds B h S hs e hocc
  apply surviving_profile_classes
  exact actual_profile_geometric_filter B h S hs ht hd (actualCanonicalLines B S e)
    (actual_canonical_three_lower B h S hs ht e hocc) hh.1

theorem actual_canonical_ordinary_energy_bound (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) (hd : 0≤orderedLinkDeviation B S)
    (e : (↥(through B S)) ≃ PLabel)
    (hocc : ∀ L∈planeSet,∃ z : Point,z∉S ∧ labeledSignature B S e z=L)
    (hp : actualTightProfile B S∈ordinaryProfiles) :
    4*orderedLinkDeviation B S ≤ lineOrderedNegativeEnergy B (through B S) ∧
    0<lineOrderedNegativeEnergy B (through B S) := by
  have he := (actual_canonical_line_bounds B h S hs e hocc).2
  have hm := actual_canonical_three_lower B h S hs ht e hocc
  have h4 := ordinary_profile_three_lower _ hp
  have hh := actual_profile_contribution_exact B h S hs ht hd
  have hnum := ordinary_numeric _ hp
  omega
#print axioms actual_canonical_surviving_classes
#print axioms actual_canonical_ordinary_energy_bound
end DotLean001
