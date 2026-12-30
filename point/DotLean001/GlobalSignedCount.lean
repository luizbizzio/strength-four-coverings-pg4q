import DotLean001.OrderedDoubleCount
open Finset
open scoped BigOperators
namespace DotLean001

def orderedBlockDev (B : Family b) (q : Fin b × Fin b) : ℤ :=
  if q.1=q.2 then 0 else ((B q.1∩B q.2).card:ℤ)-13

theorem global_ordered_signed_count (B : Family b) (hlin : (∑ q : Fin b × Fin b,orderedBlockDev B q)=1560) :
    (∑ p∈orderedPairs (univ : Finset Point),∑ q : Fin b × Fin b,
      if p.1∈B q.1∩B q.2 ∧ p.2∈B q.1∩B q.2 then orderedBlockDev B q else 0) =
    182*1560+∑ q : Fin b × Fin b,(26+orderedBlockDev B q)*orderedBlockDev B q*(orderedBlockDev B q-1) := by
  rw [weighted_ordered_intersection]
  have hterm (q : Fin b × Fin b) :
     ((B q.1∩B q.2).card:ℤ)*(((B q.1∩B q.2).card:ℤ)-1)*orderedBlockDev B q =
      182*orderedBlockDev B q+(26+orderedBlockDev B q)*orderedBlockDev B q*(orderedBlockDev B q-1) := by
    unfold orderedBlockDev
    by_cases h : q.1=q.2
    · simp [h]
    · simp [h]
      ring
  simp_rw [hterm,sum_add_distrib,←mul_sum,hlin]
#print axioms global_ordered_signed_count
end DotLean001
