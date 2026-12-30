import DotLean001.LinkSecondMoment
import DotLean001.ProfileExact
open Finset
open scoped BigOperators
namespace DotLean001
def signatureExcess (B : Family b) (S : Finset Point) (z : Point) : Nat :=
  (linkSignature B S z).card-4
def positiveSignaturePoints (B : Family b) (S : Finset Point) : Finset Point :=
  (univ\S).filter (fun z => 0<signatureExcess B S z)

theorem tight_profile_sum (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) :
    (∑ z∈positiveSignaturePoints B S,signatureExcess B S z)=22 := by
  unfold positiveSignaturePoints
  rw [sum_filter]
  have he (z : Point) : (if 0<signatureExcess B S z then signatureExcess B S z else 0)=signatureExcess B S z := by
    by_cases hh : 0<signatureExcess B S z
    · simp [hh]
    · simp [hh,show signatureExcess B S z=0 by omega]
  simp_rw [he]
  exact tight_link_excess B h S hs ht

theorem tight_profile_sq (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) (hd : 0≤orderedLinkDeviation B S) :
    146≤∑ z∈positiveSignaturePoints B S,(signatureExcess B S z)^2 := by
  have hmoment := ordered_link_second_moment B h S hs
  rw [ht] at hmoment
  have hh : ((13:Nat):ℤ)-13=0 := by norm_num
  rw [hh] at hmoment
  norm_num only [mul_zero,sub_zero,zero_pow] at hmoment
  have hq : (146:ℤ)≤∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-4)^2 := by linarith
  have hc : (∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-4)^2)=
      ∑ z∈univ\S,((signatureExcess B S z:Nat):ℤ)^2 := by
    apply sum_congr rfl
    intro z hz
    unfold signatureExcess
    rw [Nat.cast_sub (signature_card_bounds B h S hs ht z (mem_sdiff.mp hz).2).1,Nat.cast_ofNat]
  rw [hc] at hq
  have hnat : 146≤∑ z∈univ\S,(signatureExcess B S z)^2 := by exact_mod_cast hq
  unfold positiveSignaturePoints
  rw [sum_filter]
  have he (z : Point) : (if 0<signatureExcess B S z then (signatureExcess B S z)^2 else 0)=(signatureExcess B S z)^2 := by
    by_cases hh : 0<signatureExcess B S z
    · simp [hh]
    · simp [hh,show signatureExcess B S z=0 by omega]
  simp_rw [he]
  exact hnat

theorem tight_profile_part_bounds (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13)
    (z : Point) (hz : z∈positiveSignaturePoints B S) :
    0<signatureExcess B S z ∧ signatureExcess B S z≤9 := by
  refine ⟨(mem_filter.mp hz).2,?_⟩
  have hb := signature_card_bounds B h S hs ht z (mem_sdiff.mp (mem_filter.mp hz).1).2
  unfold signatureExcess
  omega

#print axioms tight_profile_sum
#print axioms tight_profile_sq
#print axioms tight_profile_part_bounds
end DotLean001
