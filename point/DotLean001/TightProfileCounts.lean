import DotLean001.TightProfileList
import DotLean001.ProfileClassification
open Finset
namespace DotLean001

theorem actual_profile_one_of_27 (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) (hd : 0≤orderedLinkDeviation B S) :
      actualTightProfile B S∈exactProfiles := by
  have hp := actual_profile_admissible B h S hs ht hd
  have hf : actualTightProfile B S∈admissibleProfiles.toFinset := List.mem_toFinset.mpr hp
  rw [exact_profile_set] at hf
  exact List.mem_toFinset.mp hf

theorem actual_profile_length (B : Family b) (S : Finset Point) :
    (actualTightProfile B S).length=(positiveSignaturePoints B S).card := by
  unfold actualTightProfile
  rw [(List.mergeSort_perm _ _).length_eq,List.length_map]
  simp

theorem actual_small_population_count (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) :
    ((univ\S).filter (fun z => (linkSignature B S z).card=4)).card =
     118-(actualTightProfile B S).length := by
  have hb (z : Point) (hz : z∈univ\S) : 4≤(linkSignature B S z).card :=
    (signature_card_bounds B h S hs ht z (mem_sdiff.mp hz).2).1
  have hsplit : ((univ\S).filter (fun z => (linkSignature B S z).card=4)) =
      (univ\S)\positiveSignaturePoints B S := by
    ext z
    simp only [mem_filter,mem_sdiff,positiveSignaturePoints,signatureExcess]
    constructor
    · rintro ⟨⟨hz,hn⟩,hc⟩
      refine ⟨⟨hz,hn⟩,?_⟩
      simp [hc]
    · rintro ⟨⟨hz,hn⟩,hc⟩
      have hh := hb z (mem_sdiff.mpr ⟨hz,hn⟩)
      have hnp : ¬0<(linkSignature B S z).card-4 := fun hp => hc ⟨⟨hz,hn⟩,hp⟩
      exact ⟨⟨hz,hn⟩,by omega⟩
  have hsub : positiveSignaturePoints B S ⊆ univ\S := filter_subset _ _
  rw [hsplit,card_sdiff hsub,actual_profile_length]
  simp [card_sdiff (subset_univ S),hs]
#print axioms actual_profile_one_of_27
#print axioms actual_small_population_count
end DotLean001
