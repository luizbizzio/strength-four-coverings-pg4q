import DotLean001.GlobalSignedCount
import DotLean001.LinkMoment
import DotLean001.BlockExcessRows
open Finset
open scoped BigOperators
namespace DotLean001
theorem orderedBlockDev_eq_real (B : Family b) (q : Fin b × Fin b) :
    (orderedBlockDev B q:ℝ)=blockDeviationMatrix B q.1 q.2 := by
  unfold orderedBlockDev blockDeviationMatrix
  split <;> simp_all
theorem sum_ordered_blockDev (B : Family 120) (h : IsCovering B) :
    (∑ q : Fin 120 × Fin 120,orderedBlockDev B q)=1560 := by
  have he : (∑ q : Fin 120 × Fin 120,(orderedBlockDev B q:ℝ))=
      ∑ i : Fin 120,∑ j : Fin 120,blockDeviationMatrix B i j := by
    simp_rw [orderedBlockDev_eq_real]
    exact Fintype.sum_prod_type _
  have hr : (∑ q : Fin 120 × Fin 120,(orderedBlockDev B q:ℝ))=1560 := by
    rw [he]
    simp_rw [block_deviation_row_sum B h]
    norm_num
  exact_mod_cast hr

theorem actual_weighted_link_row (B : Family b) (x y : Point) :
    (∑ q : Fin b × Fin b,
      if x∈B q.1∩B q.2 ∧ y∈B q.1∩B q.2 then orderedBlockDev B q else 0) =
        orderedLinkDeviation B ({x,y}:Finset Point) := by
  classical
  let S : Finset Point := {x,y}
  have hterm (q : Fin b × Fin b) :
      (if x∈B q.1∩B q.2 ∧ y∈B q.1∩B q.2 then orderedBlockDev B q else 0) =
      if q∈orderedPairs (through B S) then ((B q.1∩B q.2).card:ℤ)-13 else 0 := by
    rcases q with ⟨i,j⟩
    by_cases he : i=j
    · subst j
      simp [orderedBlockDev,ordered_pair_mem]
    · simp only [orderedBlockDev,Prod.fst,Prod.snd,he,if_false,ordered_pair_mem,mem_filter,mem_univ,true_and,through,S,insert_subset_iff,singleton_subset_iff,mem_inter]
      congr 1
      apply propext
      tauto
  simp_rw [hterm,←sum_filter]
  have hf : (univ.filter (fun q : Fin b × Fin b => q∈orderedPairs (through B S))) =
        orderedPairs (through B S) := by ext q; simp
  rw [hf]
  rfl
theorem actual_global_signed_identity (B : Family 120) (h : IsCovering B) :
    (∑ p∈orderedPairs (univ : Finset Point),orderedLinkDeviation B ({p.1,p.2}:Finset Point)) =
      182*1560+∑ q : Fin 120 × Fin 120,(26+orderedBlockDev B q)*orderedBlockDev B q*(orderedBlockDev B q-1) := by
  have hh := global_ordered_signed_count B (sum_ordered_blockDev B h)
  simp_rw [actual_weighted_link_row B] at hh
  exact hh
#print axioms sum_ordered_blockDev
#print axioms actual_global_signed_identity
end DotLean001
