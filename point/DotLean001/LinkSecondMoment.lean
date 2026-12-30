import DotLean001.LinkMoment
open Finset
open scoped BigOperators
namespace DotLean001
theorem ordered_link_second_moment (B : Family b) (h : IsCovering B) (S : Finset Point) (hs : S.card=2) :
    orderedLinkDeviation B S =
      (∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-4)^2) -
      146 - 9*(((through B S).card:ℤ)-13) - 11*(((through B S).card:ℤ)-13)^2 := by
  let n := (through B S).card
  have hn : 13≤n := pair_min B h S hs
  have hz (z : Point) : z∈univ\S → 4≤(linkSignature B S z).card := by
    intro hz
    exact triple_min B h _ (by rw [card_insert_of_not_mem (mem_sdiff.mp hz).2,hs])
  have hnpos : 1≤n := by omega
  have hcard (U : Finset (Fin b)) (hp : 1≤U.card) :
      ((orderedPairs U).card:ℤ) = (U.card:ℤ)*((U.card:ℤ)-1) := by
    rw [ordered_pairs_card,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one]
  have hsplit : (∑ z : Point,((orderedPairs (linkSignature B S z)).card:ℤ)) =
      (∑ z∈univ\S,((orderedPairs (linkSignature B S z)).card:ℤ))+
       ∑ z∈S,((orderedPairs (linkSignature B S z)).card:ℤ) := by
    exact (sum_sdiff (subset_univ S)).symm
  have hin : (∑ z∈S,((orderedPairs (linkSignature B S z)).card:ℤ))=2*((n:ℤ)*((n:ℤ)-1)) := by
    calc
      _ = ∑ _z∈S,((orderedPairs (through B S)).card:ℤ) := by
        apply sum_congr rfl
        intro z hz
        rw [link_signature_if_mem_pair B S z hz]
      _ = _ := by simp [hs,hcard _ hnpos,nsmul_eq_mul,n]
  have hout : (∑ z∈univ\S,((orderedPairs (linkSignature B S z)).card:ℤ)) =
      (∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-4)^2) +
      7*(∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-4)) + 1416 := by
    have hterm (z : Point) (hmem : z∈univ\S) :
       ((orderedPairs (linkSignature B S z)).card:ℤ) =
        (((linkSignature B S z).card:ℤ)-4)^2 + 7*(((linkSignature B S z).card:ℤ)-4)+12 := by
      rw [hcard _ (by have := hz z hmem; omega)]
      ring
    have he := sum_congr rfl hterm
    rw [he,sum_add_distrib,sum_add_distrib,←mul_sum]
    simp [card_sdiff (subset_univ S),hs,nsmul_eq_mul]
  have hexcess : (∑ z∈univ\S,(((linkSignature B S z).card:ℤ)-4))=
      22+38*((n:ℤ)-13) := by
    have hnum := triple_excess_sum B h S hs
    have hcast : (∑ z∈univ\S,((linkSignature B S z).card-4 : Nat))=
             22+38*(n-13) := by simpa [linkSignature,n] using hnum
    have hc : ((∑ z∈univ\S,((linkSignature B S z).card-4 : Nat)):ℤ)=
            22+38*((n:ℤ)-13) := by exact_mod_cast hcast
    calc
      _ = ∑ z∈univ\S,(((linkSignature B S z).card-4 : Nat):ℤ) := by
        apply sum_congr rfl
        intro z hmem
        rw [Nat.cast_sub (hz z hmem),Nat.cast_ofNat]
      _ = _ := hc
  rw [link_deviation_exact,hsplit,hin,hout,hexcess,hcard _ hnpos]
  change _ = _ 
  dsimp [n]
  ring
#print axioms ordered_link_second_moment
end DotLean001
