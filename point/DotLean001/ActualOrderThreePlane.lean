import DotLean001.ExtremalSupport
import DotLean001.ActualMatchingSeed
import DotLean001.PlaneCanonicalBase
open Finset
open scoped BigOperators
namespace DotLean001
theorem actual_tight_link_is_plane (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (hd : 0≤orderedLinkDeviation B S)
    (e : (↥(through B S)) ≃ PLabel) :
    IsOrderThreePlane (smallSignatureFamily B S e) := by
  obtain ⟨w,hw,hl,hW⟩ := actual_matching_seed B h S hs ht hd e
  have hsize := fun A hA => actual_small_signatures_size B S e A hA
  have hmeet := fun A hA C hC => actual_small_signatures_meet B h S hs ht e A C hA hC
  obtain ⟨hc,hdg,_⟩ := four_family_is_plane _ w hsize hmeet hw hl hW
  exact ⟨hc,hsize,hdg,hmeet⟩
#print axioms actual_tight_link_is_plane
end DotLean001
