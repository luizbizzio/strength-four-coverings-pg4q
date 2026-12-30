import DotLean001.ActualOrderThreePlane
import DotLean001.PlaneCanonicalFinal
open Finset
open scoped BigOperators
namespace DotLean001
theorem labeledSignature_comp (B : Family b) (S : Finset Point) (z : Point)
    (a : (↥(through B S)) ≃ PLabel) (e : PLabel ≃ PLabel) :
    relabelSig e (labeledSignature B S a z)=labeledSignature B S (a.trans e) z := by
  ext v
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [relabel_mem,mem_labeledSignature,mem_labeledSignature]
  simp

theorem smallSignatureFamily_comp (B : Family b) (S : Finset Point)
    (a : (↥(through B S)) ≃ PLabel) (e : PLabel ≃ PLabel) :
    relabelPlane e (smallSignatureFamily B S a)=smallSignatureFamily B S (a.trans e) := by
  unfold relabelPlane smallSignatureFamily
  rw [Finset.image_image]
  congr 1
  funext z
  exact labeledSignature_comp B S z a e

theorem actual_tight_link_canonical (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13)
    (hd : 0≤orderedLinkDeviation B S) :
    ∃ e : (↥(through B S)) ≃ PLabel,smallSignatureFamily B S e=planeSet := by
  let a := actualLabelEquiv B S ht
  have hp := actual_tight_link_is_plane B h S hs ht hd a
  obtain ⟨e,he⟩ := order_three_plane_canonical (smallSignatureFamily B S a) hp
  exact ⟨a.trans e,by rwa [smallSignatureFamily_comp B S a e] at he⟩

theorem canonical_lines_actual_occurrences (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet) :
    ∀ L∈planeSet,∃ z : Point,z∉S ∧ labeledSignature B S e z=L := by
  intro L hL
  rw [←hcanon] at hL
  obtain ⟨z,hz,he⟩ := mem_image.mp hL
  exact ⟨z,(mem_sdiff.mp (mem_filter.mp hz).1).2,he⟩
#print axioms actual_tight_link_canonical
end DotLean001
