import DotLean001.ActualCanonicalEnergy
import DotLean001.NormReduced9751
import DotLean001.NormReduced9661
import DotLean001.NormReduced8851
open Finset
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false
attribute [local irreducible] typedIndexed typedChoices restrictedIndex

theorem actual_special_profile_9751 (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (hp : actualTightProfile B S=[9,7,5,1]) :
    lineOrderedNegativeEnergy B (through B S)=32 ∧
      (∀ i∈through B S,∀ j∈through B S,i≠j→ orderedBlockDev B (i,j)≤1) := by
  obtain ⟨x,y,z,w,hl,hi,hm⟩ := actual_canonical_tuple_of_four_profile
    B h S hs ht e hcanon 9 7 5 1 hp
  obtain ⟨hc,hbound⟩ := class_9751_proved _ hi
  have he := actual_canonical_link_energy B h S hs ht e hcanon x y z w hl hm
  rw [hc] at he
  refine ⟨by omega,?_⟩
  intro i hi j hj hne
  exact typed_pair_bound_transfers B h S hs ht e hcanon x y z w hl hm hbound i j hi hj hne

theorem actual_special_profile_9661 (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (hp : actualTightProfile B S=[9,6,6,1]) :
    (lineOrderedNegativeEnergy B (through B S)=36 ∨
      lineOrderedNegativeEnergy B (through B S)=108) ∧
      (∀ i∈through B S,∀ j∈through B S,i≠j→ orderedBlockDev B (i,j)≤1) := by
  obtain ⟨x,y,z,w,hl,hi,hm⟩ := actual_canonical_tuple_of_four_profile
    B h S hs ht e hcanon 9 6 6 1 hp
  obtain ⟨hc,hbound⟩ := class_9661_proved _ hi
  have he := actual_canonical_link_energy B h S hs ht e hcanon x y z w hl hm
  refine ⟨?_,?_⟩
  · rcases hc with hc|hc
    · left
      rw [hc] at he
      omega
    · right
      rw [hc] at he
      omega
  · intro i hi j hj hne
    exact typed_pair_bound_transfers B h S hs ht e hcanon x y z w hl hm hbound i j hi hj hne

theorem actual_special_profile_8851 (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (hp : actualTightProfile B S=[8,8,5,1]) :
    lineOrderedNegativeEnergy B (through B S)=36 ∧
      (∀ i∈through B S,∀ j∈through B S,i≠j→ orderedBlockDev B (i,j)≤1) := by
  obtain ⟨x,y,z,w,hl,hi,hm⟩ := actual_canonical_tuple_of_four_profile
    B h S hs ht e hcanon 8 8 5 1 hp
  obtain ⟨hc,hbound⟩ := class_8851_proved _ hi
  have he := actual_canonical_link_energy B h S hs ht e hcanon x y z w hl hm
  rw [hc] at he
  refine ⟨by omega,?_⟩
  intro i hi j hj hne
  exact typed_pair_bound_transfers B h S hs ht e hcanon x y z w hl hm hbound i j hi hj hne

#print axioms actual_special_profile_9751
#print axioms actual_special_profile_9661
#print axioms actual_special_profile_8851
end DotLean001
