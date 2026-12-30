import DotLean001.ActualLineAggregate
import DotLean001.TightProfileCounts
import DotLean001.ProfileBounds
open Finset
open scoped BigOperators
namespace DotLean001

theorem actual_profile_excess_mem (B : Family b) (S : Finset Point) (g : Nat) :
    g∈actualTightProfile B S ↔ ∃ z∈positiveSignaturePoints B S,signatureExcess B S z=g := by
  classical
  unfold actualTightProfile
  rw [(List.mergeSort_perm _ _).mem_iff,List.mem_map]
  simp

theorem actual_profile_square_identity (B : Family b) (S : Finset Point) :
    ((actualTightProfile B S).map (fun g : Nat => (g*g : Nat))).sum =
      ∑ z∈positiveSignaturePoints B S,(signatureExcess B S z)^2 := by
  classical
  let T := positiveSignaturePoints B S
  unfold actualTightProfile
  have hp := List.mergeSort_perm (T.toList.map (signatureExcess B S)) (fun a b => decide (b≤a))
  rw [(hp.map (fun g : Nat => (g*g : Nat))).sum_eq,List.map_map]
  rw [←List.sum_toFinset _ (Finset.nodup_toList T)]
  simp [T,Function.comp_def,pow_two]

theorem actual_profile_moment_exact (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) :
    orderedLinkDeviation B S = (Int.ofNat (((actualTightProfile B S).map (fun g : Nat => (g*g : Nat))).sum))-146 := by
  have hmoment := ordered_link_second_moment B h S hs
  rw [ht] at hmoment
  have hh : ((13:Nat):ℤ)-13=0 := by norm_num
  rw [hh] at hmoment
  norm_num only [mul_zero,sub_zero,zero_pow] at hmoment
  have hc : (∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-4)^2)=
      ∑ z∈univ\S,((signatureExcess B S z:Nat):ℤ)^2 := by
    apply sum_congr rfl
    intro z hz
    unfold signatureExcess
    rw [Nat.cast_sub (signature_card_bounds B h S hs ht z (mem_sdiff.mp hz).2).1,Nat.cast_ofNat]
  rw [hc] at hmoment
  have hf : (∑ z∈positiveSignaturePoints B S,((signatureExcess B S z:Nat):ℤ)^2) =
      ∑ z∈univ\S,((signatureExcess B S z:Nat):ℤ)^2 := by
    unfold positiveSignaturePoints
    rw [sum_filter]
    apply sum_congr rfl
    intro z hz
    by_cases hp : 0<signatureExcess B S z
    · simp [hp]
    · simp [hp,show signatureExcess B S z=0 by omega]
  rw [←hf] at hmoment
  have hq := actual_profile_square_identity B S
  have hcast : (Int.ofNat (((actualTightProfile B S).map (fun g : Nat => (g*g : Nat))).sum)) =
      ∑ z∈positiveSignaturePoints B S,((signatureExcess B S z:Nat):ℤ)^2 := by
    calc
      Int.ofNat (((actualTightProfile B S).map (fun g : Nat => (g*g : Nat))).sum) =
          Int.ofNat (∑ z∈positiveSignaturePoints B S,(signatureExcess B S z)^2) :=
            congrArg Int.ofNat hq
      _ = _ := by
        change ((∑ z∈positiveSignaturePoints B S,(signatureExcess B S z)^2 : Nat):ℤ) = _
        push_cast
        first | rfl | (apply sum_congr rfl; intro z hz; rfl)
  rw [←hcast] at hmoment
  exact hmoment

theorem profile_square_even (p : List Nat) (hp : p∈exactProfiles) :
    (Int.ofNat ((p.map (fun g : Nat => (g*g : Nat))).sum))%2=0 := by
  have hh : ∀ q∈exactProfiles, (Int.ofNat ((q.map (fun g : Nat => (g*g : Nat))).sum))%2=0 := by decide
  exact hh p hp

theorem actual_profile_contribution_exact (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) (hd : 0≤orderedLinkDeviation B S) :
    orderedLinkDeviation B S=2*profileContribution (actualTightProfile B S) := by
  have hp := actual_profile_one_of_27 B h S hs ht hd
  have hev := profile_square_even _ hp
  have hm := actual_profile_moment_exact B h S hs ht
  unfold profileContribution
  omega

theorem actual_profile_geometric_filter (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) (hd : 0≤orderedLinkDeviation B S)
    (E : Finset (Finset (Fin b)))
    (hm3 : (minThreeLines (actualTightProfile B S):ℤ)≤(actualThreeLines B E).card)
    (hline : orderedLinkDeviation B S≤26-2*((actualThreeLines B E).card:ℤ)) :
    actualTightProfile B S∈survivingProfiles := by
  have h27 := actual_profile_one_of_27 B h S hs ht hd
  have hm := actual_profile_contribution_exact B h S hs ht hd
  have hh : profileContribution (actualTightProfile B S)≤13-minThreeLines (actualTightProfile B S) := by omega
  unfold survivingProfiles
  exact List.mem_filter.mpr ⟨h27,by simpa using hh⟩

theorem surviving_profile_classes (p : List Nat) (hp : p∈survivingProfiles) :
    p∈coreProfiles ∨ p∈typeAProfiles ∨ p∈ordinaryProfiles ∨ p∈specialProfiles := by
  have hm : p∈survivingProfiles.toFinset := List.mem_toFinset.mpr hp
  rw [survivor_classes_exact] at hm
  exact (by simpa [List.mem_append,or_assoc] using hm)

theorem ordinary_scaled_charge_bound (p : List Nat) (hp : p∈ordinaryProfiles) (e : ℤ)
    (he : 16≤e) : 8*profileContribution p≤e := by
  have hh := ordinary_numeric p hp
  omega

theorem ordinary_profile_three_lower (p : List Nat) (hp : p∈ordinaryProfiles) :
    4 ≤ minThreeLines p := by
  simp [ordinaryProfiles] at hp
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp <;> subst p <;> decide
#print axioms actual_profile_contribution_exact
#print axioms actual_profile_geometric_filter
end DotLean001
