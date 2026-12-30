import DotLean001.TightProfileCounts
import DotLean001.CodeList
open Finset
open scoped BigOperators
namespace DotLean001

theorem actual_profile_part_count (B : Family b) (S : Finset Point) (k : Nat) :
    (actualTightProfile B S).count k =
      ((positiveSignaturePoints B S).filter (fun z => signatureExcess B S z=k)).card := by
  classical
  let T := positiveSignaturePoints B S
  let L := T.toList.map (signatureExcess B S)
  let cmp := fun a b : Nat => decide (b≤a)
  change (L.mergeSort cmp).count k = _
  rw [(List.mergeSort_perm L cmp).count_eq k]
  have he : (↑L : Multiset Nat) = T.val.map (signatureExcess B S) := by
    dsimp [L]
    first
    | rw [Multiset.coe_map,Finset.coe_toList]
    | rw [←Multiset.map_coe,Finset.coe_toList]
    | change (↑(T.toList.map (signatureExcess B S)) : Multiset Nat)=_
      rw [Multiset.coe_map]
      congr 1
      exact Multiset.coe_toList T.val
  have hh : (↑L : Multiset Nat).count k =
      ((positiveSignaturePoints B S).filter (fun z=>signatureExcess B S z=k)).card := by
    rw [he,count_map_eq_filter_card]
  first
  | simpa only [Multiset.coe_count] using hh
  | simpa only [Multiset.count_coe] using hh
  | simpa using hh
  
theorem actual_profile_count_size (B : Family b) (S : Finset Point)
    (k : Nat) (hk : 0<k) :
    (actualTightProfile B S).count k =
      ((univ\S).filter (fun z => (linkSignature B S z).card=4+k)).card := by
  classical
  rw [actual_profile_part_count]
  have hh : (positiveSignaturePoints B S).filter (fun z => signatureExcess B S z=k)=
      (univ\S).filter (fun z => (linkSignature B S z).card=4+k) := by
    ext z
    simp only [positiveSignaturePoints,mem_filter,signatureExcess]
    constructor
    · rintro ⟨⟨hz,hpos⟩,he⟩
      exact ⟨hz,by omega⟩
    · rintro ⟨hz,he⟩
      exact ⟨⟨hz,by omega⟩,by omega⟩
  rw [hh]

theorem actual_profile_full_count (B : Family b) (S : Finset Point) :
    (actualTightProfile B S).count 9 =
      ((univ\S).filter (fun z => (linkSignature B S z).card=13)).card := by
  exact actual_profile_count_size B S 9 (by decide)

theorem actual_profile_part_witness (B : Family b) (S : Finset Point)
    (k : Nat) (hk : 0<k) (hp : k∈actualTightProfile B S) :
    ∃ z∈univ\S, (linkSignature B S z).card=4+k := by
  classical
  let T := positiveSignaturePoints B S
  let L := T.toList.map (signatureExcess B S)
  let cmp := fun a b : Nat => decide (b≤a)
  change k∈L.mergeSort cmp at hp
  have hm : k∈L := (List.mergeSort_perm L cmp).mem_iff.mp hp
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
  have hz' : z∈T := by simpa using hz
  have hpos := (mem_filter.mp hz').2
  have hzU := (mem_filter.mp hz').1
  have hev : (linkSignature B S z).card-4=k := he
  exact ⟨z,hzU,by omega⟩

-- Pure arithmetic on the already-certified exact 27-element list. No
-- enumeration of incidence configurations is repeated.
theorem exact_profile_matching_cases :
    ∀ p∈exactProfiles,
      p.count 9<38 ∧
      (3*(38-p.count 9)<118-p.length ∨
       (3*(38-p.count 9)=118-p.length ∧ (7∈p ∨ 8∈p)) ∨
       (p.count 9=0 ∧ p.length=5 ∧ 8∈p)) := by decide

#print axioms actual_profile_part_count
#print axioms actual_profile_full_count
#print axioms actual_profile_part_witness
#print axioms exact_profile_matching_cases
end DotLean001
