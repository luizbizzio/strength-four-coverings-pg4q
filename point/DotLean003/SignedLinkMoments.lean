import DotLean003.SignedCounting
open Finset
open scoped BigOperators
namespace DotLean003.Signed

open DotLean002
variable {q : ℕ}

def linkSignature (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (z : Spectral.Pt q) : Finset (Spectral.Pt q) := through B (insert z S)

def orderedLinkDeviation (B : Spectral.Family q)
    (S : Finset (Spectral.Pt q)) : ℤ :=
  ∑ ij∈orderedPairs (through B S), (((B ij.1∩B ij.2).card : ℤ)-(r q:ℤ))

theorem ordered_link_intersection_count (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) :
    (∑ ij∈orderedPairs (through B S),(B ij.1∩B ij.2).card)=
      ∑ z : Spectral.Pt q,(orderedPairs (linkSignature B S z)).card := by
  have hterm (ij : Spectral.Pt q × Spectral.Pt q) : (B ij.1∩B ij.2).card =
      ∑ z : Spectral.Pt q,if z∈B ij.1∩B ij.2 then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hfilter : (univ.filter (fun z : Spectral.Pt q => z∈B ij.1∩B ij.2))=B ij.1∩B ij.2 := by ext z; simp
    rw [hfilter]
    simp
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [←sum_filter]
  have he :
      (orderedPairs (through B S)).filter (fun ij => z∈B ij.1∩B ij.2)=
       orderedPairs (linkSignature B S z) := by
    ext ij
    rcases ij with ⟨i,j⟩
    simp only [mem_filter,ordered_pair_mem,mem_inter,through,mem_univ,true_and,linkSignature,insert_subset_iff]
    tauto
  rw [he]
  simp

theorem link_deviation_exact (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) :
    orderedLinkDeviation B S =
      (∑ z : Spectral.Pt q,((orderedPairs (linkSignature B S z)).card:ℤ)) -
      (r q:ℤ)*((orderedPairs (through B S)).card:ℤ) := by
  unfold orderedLinkDeviation
  rw [sum_sub_distrib]
  have h : (∑ ij∈orderedPairs (through B S),((B ij.1∩B ij.2).card:ℤ))=
      ∑ z : Spectral.Pt q,((orderedPairs (linkSignature B S z)).card:ℤ) := by
    exact_mod_cast ordered_link_intersection_count B S
  rw [h]
  simp [nsmul_eq_mul,mul_comm]

theorem link_signature_if_mem_pair (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (z : Spectral.Pt q) (hz : z∈S) : linkSignature B S z=through B S := by
  unfold linkSignature
  rw [insert_eq_of_mem hz]

theorem ordered_pair_poly (U : Finset (Spectral.Pt q)) :
      ((orderedPairs U).card:ℤ)=(U.card:ℤ)*((U.card:ℤ)-1) := by
  by_cases h : U.card=0
  · simp [ordered_pairs_card,h]
  · rw [ordered_pairs_card,Nat.cast_mul,Nat.cast_sub (by omega : 1≤U.card),Nat.cast_one]

theorem tight_link_excess_sum (hq : 4 ≤ q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (S : Finset (Spectral.Pt q))
    (hs : S.card=2) (ht : (through B S).card = r q) :
    (∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-((q:ℤ)+1))) =
      ((q:ℤ)-1)*(q:ℤ)^2+((q:ℤ)+1) := by
  have hk : 2 ≤ k q := by have := k_ge_four (by omega : 3≤q); omega
  have hv : 2 ≤ v q := by have := k_le_v (by omega : 1≤q); omega
  have he := extension_double_count B h.uniform S
  rw [hs,ht] at he
  have hc : (∑ z∈univ\S,((linkSignature B S z).card:ℤ)) =
      (r q:ℤ)*((k q:ℤ)-2) := by
    have hc' : (∑ z∈univ\S, (linkSignature B S z).card) = r q*(k q-2) := he
    have hcast := congrArg (fun n : ℕ => (n:ℤ)) hc'
    dsimp only at hcast
    rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_sub hk] at hcast
    exact hcast
  rw [sum_sub_distrib,hc]
  simp only [sum_const,nsmul_eq_mul,card_sdiff (subset_univ S),card_univ,Fintype.card_fin,hs]
  rw [Nat.cast_sub hv]
  norm_num
  <;> unfold v k r
  <;> push_cast
  <;> ring

theorem tight_link_second_moment (hq : 4 ≤ q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2) (ht : (through B S).card = r q) :
    orderedLinkDeviation B S =
      (∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-((q:ℤ)+1))^2) -
      ((q:ℤ)-1)*(q:ℤ)^4+((q:ℤ)+1)^2 := by
  have hv : 2 ≤ v q := by have := k_le_v (by omega : 1≤q); have := k_ge_four (by omega : 3≤q); omega
  have hsplit : (∑ z : Spectral.Pt q,((orderedPairs (linkSignature B S z)).card:ℤ)) =
      (∑ z∈univ\S,((orderedPairs (linkSignature B S z)).card:ℤ))+
       ∑ z∈S,((orderedPairs (linkSignature B S z)).card:ℤ) := by
    exact (sum_sdiff (subset_univ S)).symm
  have hin : (∑ z∈S,((orderedPairs (linkSignature B S z)).card:ℤ)) =
      2*((r q:ℤ)*((r q:ℤ)-1)) := by
    calc
      _ = ∑ _z∈S,((orderedPairs (through B S)).card:ℤ) := by
        apply sum_congr rfl
        intro z hz
        rw [link_signature_if_mem_pair B S z hz]
      _ = _ := by simp [hs,ordered_pair_poly,ht,nsmul_eq_mul]
  have hout : (∑ z∈univ\S,((orderedPairs (linkSignature B S z)).card:ℤ)) =
      (∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-((q:ℤ)+1))^2) +
      (2*(q:ℤ)+1)*(∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-((q:ℤ)+1))) +
      ((v q:ℤ)-2)*((q:ℤ)+1)*(q:ℤ) := by
    have hterm (z : Spectral.Pt q) (hmem : z∈univ\S) :
       ((orderedPairs (linkSignature B S z)).card:ℤ) =
        (((linkSignature B S z).card:ℤ)-((q:ℤ)+1))^2 +
        (2*(q:ℤ)+1)*(((linkSignature B S z).card:ℤ)-((q:ℤ)+1))+((q:ℤ)+1)*(q:ℤ) := by
      rw [ordered_pair_poly]
      ring
    have he := sum_congr rfl hterm
    rw [he,sum_add_distrib,sum_add_distrib,←mul_sum]
    simp [card_sdiff (subset_univ S),hs,Nat.cast_sub hv,nsmul_eq_mul]
    <;> ring
  rw [link_deviation_exact,hsplit,hin,hout,tight_link_excess_sum hq B h S hs ht,ordered_pair_poly,ht]
  unfold v k r
  push_cast
  ring

theorem ordered_link_deviation_real (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) :
    (orderedLinkDeviation B S:ℝ)=2*Spectral.d B (through B S) := by
  unfold Spectral.d
  rw [←Finset.sum_product' (through B S) (through B S) (Spectral.Delta B)]
  unfold orderedLinkDeviation orderedPairs
  push_cast
  rw [sum_filter]
  have hs :
      (∑ ij∈(through B S).product (through B S),
       if ij.1≠ij.2 then ((B ij.1∩B ij.2).card:ℝ)-(r q:ℝ) else 0) =
      (∑ ij∈(through B S).product (through B S),Spectral.Delta B ij.1 ij.2) := by
    apply sum_congr rfl
    intro ij hij
    by_cases he : ij.1=ij.2 <;> simp [Spectral.Delta,he]
  rw [hs]
  change (∑ ij∈(through B S).product (through B S),Spectral.Delta B ij.1 ij.2) =
    2*((∑ ij∈(through B S).product (through B S),Spectral.Delta B ij.1 ij.2)/2)
  ring

#print axioms tight_link_excess_sum
#print axioms tight_link_second_moment
#print axioms ordered_link_deviation_real
end DotLean003.Signed
