import DotLean001.OrderedDoubleCount
import DotLean001.TightLink
open Finset
open scoped BigOperators
namespace DotLean001
def orderedLinkDeviation (B : Family b) (S : Finset Point) : ℤ :=
  ∑ q∈orderedPairs (through B S), (((B q.1∩B q.2).card : ℤ)-13)

theorem ordered_link_intersection_count (B : Family b) (S : Finset Point) :
    (∑ q∈orderedPairs (through B S),(B q.1∩B q.2).card)=
      ∑ z : Point,(orderedPairs (linkSignature B S z)).card := by
  have hterm (q : Fin b × Fin b) : (B q.1∩B q.2).card =
      ∑ z : Point,if z∈B q.1∩B q.2 then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hfilter : (univ.filter (fun z : Point => z∈B q.1∩B q.2))=B q.1∩B q.2 := by ext z; simp
    rw [hfilter]
    simp
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [←sum_filter]
  have he :
      (orderedPairs (through B S)).filter (fun q => z∈B q.1∩B q.2)=
       orderedPairs (linkSignature B S z) := by
    ext q
    rcases q with ⟨i,j⟩
    simp only [mem_filter,ordered_pair_mem,mem_inter,through,mem_univ,true_and,linkSignature,insert_subset_iff]
    tauto
  rw [he]
  simp

theorem link_deviation_exact (B : Family b) (S : Finset Point) :
    orderedLinkDeviation B S =
      (∑ z : Point,((orderedPairs (linkSignature B S z)).card:ℤ)) -
      13*((orderedPairs (through B S)).card:ℤ) := by
  unfold orderedLinkDeviation
  rw [sum_sub_distrib]
  have h : (∑ q∈orderedPairs (through B S),((B q.1∩B q.2).card:ℤ))=
      ∑ z : Point,((orderedPairs (linkSignature B S z)).card:ℤ) := by
    exact_mod_cast ordered_link_intersection_count B S
  rw [h]
  simp [nsmul_eq_mul,mul_comm]

theorem link_signature_if_mem_pair (B : Family b) (S : Finset Point) (z : Point) (hz : z∈S) :
    linkSignature B S z=through B S := by
  unfold linkSignature
  rw [insert_eq_of_mem hz]

#print axioms ordered_link_intersection_count
#print axioms link_deviation_exact
end DotLean001
