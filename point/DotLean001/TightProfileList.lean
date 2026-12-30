import DotLean001.TightProfile
open Finset
open scoped BigOperators
namespace DotLean001
noncomputable def actualTightProfile (B : Family b) (S : Finset Point) : List Nat :=
  (((positiveSignaturePoints B S).toList.map (signatureExcess B S)).mergeSort fun a b => decide (b≤a))

theorem actual_profile_admissible (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) (hd : 0≤orderedLinkDeviation B S) :
    actualTightProfile B S∈admissibleProfiles := by
  classical
  let T := positiveSignaturePoints B S
  let L := T.toList.map (signatureExcess B S)
  let cmp := fun a b : Nat => decide (b≤a)
  let P := L.mergeSort cmp
  change P∈admissibleProfiles
  have hp : P.Perm L := List.mergeSort_perm _ _
  have hT : T.toList.toFinset=T := by simp
  have hn : T.toList.Nodup := Finset.nodup_toList _
  have hsum : P.sum=22 := by
    rw [hp.sum_eq]
    change (T.toList.map (signatureExcess B S)).sum=22
    rw [←List.sum_toFinset _ hn,hT]
    exact tight_profile_sum B h S hs ht
  have horder : P.Pairwise (fun x y => y≤x) := by
    have ho := List.mergeSort_sorted (le:=cmp)
       (fun a b c hab hbc => by simp [cmp] at *; omega)
       (fun a b => by simp [cmp]; omega) L
    simpa [cmp,P] using ho
  have hparts : ∀ x∈P,0<x ∧ x≤9 := by
    intro x hx
    have hxL := hp.mem_iff.mp hx
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hxL
    rw [←he]
    apply tight_profile_part_bounds B h S hs ht z
    simpa [T] using hz
  have hsq : 146≤(P.map (fun g => g*g)).sum := by
    rw [(hp.map (fun g => g*g)).sum_eq]
    change 146≤((T.toList.map (signatureExcess B S)).map (fun g => g*g)).sum
    rw [List.map_map,←List.sum_toFinset _ hn,hT]
    simpa [Function.comp_def,pow_two] using tight_profile_sq B h S hs ht hd
  exact profile_iff P |>.mpr ⟨hsum,horder,hparts,hsq⟩

#print axioms actual_profile_admissible
end DotLean001
