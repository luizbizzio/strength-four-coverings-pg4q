import DotLean003.RegularBridge
open Finset
open scoped BigOperators
namespace DotLean003
open DotLean002
variable {q : ℕ}

def pairExcess (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) : ℕ :=
  (through B S).card-r q

def tripleExcess (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) (z : Spectral.Pt q) : ℕ :=
  (Signed.linkSignature B S z).card-(q+1)

theorem pairExcess_le_r (hq : 4≤q) (B : Spectral.Family q)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2) :
    pairExcess B S≤r q := by
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1<S.card by omega)
  have hS : ({a,b}:Finset (Spectral.Pt q))=S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    · simp [hne,hs]
  let h := square_regular hq B hc
  have hnon : ∀ y : Spectral.Pt q,0≤Spectral.Phi B a y := Spectral.point_excess_nonnegative B h a
  have hh := single_le_sum (f:=fun y=>Spectral.Phi B a y) (fun y _=>hnon y) (mem_univ b)
  rw [Spectral.point_excess_row_sum B h a] at hh
  simp only [Spectral.Phi,hne,if_false,hS] at hh
  have hmin := pair_min (by omega : 3≤q) hc S hs
  have hcast : (pairExcess B S:ℝ)=((through B S).card:ℝ)-(r q:ℝ) := by
    simp [pairExcess,Nat.cast_sub hmin]
  rw [←hcast] at hh
  exact_mod_cast hh

theorem triple_excess_sum_general_Z (hq : 4≤q) (B : Spectral.Family q)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2) :
    (∑ z∈univ\S,(((Signed.linkSignature B S z).card:ℤ)-((q:ℤ)+1))) =
      ((q:ℤ)-1)*(q:ℤ)^2+((q:ℤ)+1)+
      ((k q:ℤ)-2)*(((through B S).card:ℤ)-(r q:ℤ)) := by
  have hk : 2≤k q := by have := k_ge_four (by omega : 3≤q); omega
  have hv : 2≤v q := by have := v_ge_four (by omega : 3≤q); omega
  have he := extension_double_count B hc.1 S
  rw [hs] at he
  have hc' : (∑ z∈univ\S,(Signed.linkSignature B S z).card)=(through B S).card*(k q-2) := he
  have hcast := congrArg (fun n:ℕ=>(n:ℤ)) hc'
  dsimp only at hcast
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_sub hk] at hcast
  have hsum : (∑ z∈univ\S,((Signed.linkSignature B S z).card:ℤ))=
      ((through B S).card:ℤ)*((k q:ℤ)-2) := by exact hcast
  rw [sum_sub_distrib,hsum]
  simp only [sum_const,nsmul_eq_mul,card_sdiff (subset_univ S),card_univ,Fintype.card_fin,hs]
  rw [Nat.cast_sub hv]
  norm_num
  <;> unfold v k r
  <;> push_cast
  <;> ring

theorem triple_excess_sum_general (hq : 4≤q) (B : Spectral.Family q)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2) :
    (∑ z∈univ\S,tripleExcess B S z)=
      (q-1)*q^2+(q+1)+(k q-2)*pairExcess B S := by
  have hz := triple_excess_sum_general_Z hq B hc S hs
  have hmin := pair_min (by omega : 3≤q) hc S hs
  have hcSum : ((∑ z∈univ\S,tripleExcess B S z:ℕ):ℤ)=
      ∑ z∈univ\S,(((Signed.linkSignature B S z).card:ℤ)-((q:ℤ)+1)) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro z hzm
    unfold tripleExcess
    rw [Nat.cast_sub (square_triple_min hq B hc S hs z hzm)]
    push_cast <;> norm_num <;> ring
  rw [hz] at hcSum
  have hcast : (((q-1)*q^2+(q+1)+(k q-2)*pairExcess B S:ℕ):ℤ)=
      ((q:ℤ)-1)*(q:ℤ)^2+((q:ℤ)+1)+
      ((k q:ℤ)-2)*(((through B S).card:ℤ)-(r q:ℤ)) := by
    have hk : 2≤k q := by have := k_ge_four (by omega : 3≤q); omega
    unfold pairExcess
    push_cast [Nat.cast_sub (by omega : 1≤q),Nat.cast_sub hk,Nat.cast_sub hmin] <;> norm_num <;> ring
  rw [←hcast] at hcSum
  exact_mod_cast hcSum

#print axioms pairExcess_le_r
#print axioms triple_excess_sum_general
end DotLean003
