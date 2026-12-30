import DotLean001.GlobalChargeClosure
open Finset
open scoped BigOperators
namespace DotLean001
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4096

def ordPointExcess (B : Family b) (p : Point×Point) : ℤ :=
  if p.1=p.2 then 0 else ((through B ({p.1,p.2}:Finset Point)).card:ℤ)-13

theorem ordPointExcess_real (B : Family b) (p : Point×Point) :
    (ordPointExcess B p:ℝ)=pointExcessMatrix B p.1 p.2 := by
  unfold ordPointExcess pointExcessMatrix
  split <;> simp_all

theorem ordPointExcess_nonneg (B : Family 120) (h : IsCovering B) (p : Point×Point) :
    0≤ordPointExcess B p := by
  have hh := point_excess_nonnegative B h p.1 p.2
  rw [←ordPointExcess_real] at hh
  exact_mod_cast hh

theorem actual_ordered_point_excess_sum (B : Family 120) (h : IsCovering B) :
    (∑ p∈orderedPairs (univ : Finset Point),(ordPointExcess B p:ℝ))=1560 := by
  have he : (∑ p∈orderedPairs (univ : Finset Point),(ordPointExcess B p:ℝ))=
      ∑ p : Point×Point,(ordPointExcess B p:ℝ) := by
    unfold orderedPairs
    rw [sum_filter]
    have hp : (univ : Finset Point).product univ=(univ : Finset (Point×Point)) := by ext p; simp
    rw [hp]
    apply sum_congr rfl
    intro p hp
    by_cases h : p.1=p.2 <;> simp [ordPointExcess,h]
  rw [he]
  simp_rw [ordPointExcess_real]
  rw [Fintype.sum_prod_type]
  simp_rw [point_excess_row_sum B h (by omega)]
  norm_num

theorem actual_ordered_trace_scaled (B : Family 120) (h : IsCovering B) :
    (∑ p∈orderedPairs (univ : Finset Point),twiceTriR (ordPointExcess B p))=
      ∑ q : Fin 120×Fin 120,twiceTriR (orderedBlockDev B q) := by
  have he : (∑ p∈orderedPairs (univ : Finset Point),twiceTriR (ordPointExcess B p))=
      ∑ p : Point×Point,twiceTriR (ordPointExcess B p) := by
    unfold orderedPairs
    rw [sum_filter]
    have hp : (univ : Finset Point).product univ=(univ : Finset (Point×Point)) := by ext p; simp
    rw [hp]
    apply sum_congr rfl
    intro p hp
    by_cases h : p.1=p.2 <;> simp [ordPointExcess,h,twiceTriR]
  rw [he]
  unfold twiceTriR
  simp_rw [ordPointExcess_real,orderedBlockDev_eq_real]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have h1 :
      (∑ x : Point,∑ y : Point,pointExcessMatrix B x y*(pointExcessMatrix B x y-1))=
      ∑ x : Point,∑ y : Point,((pointExcessMatrix B x y)^2-pointExcessMatrix B x y) := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    ring
  have h2 :
      (∑ i : Fin 120,∑ j : Fin 120,blockDeviationMatrix B i j*(blockDeviationMatrix B i j-1))=
      ∑ i : Fin 120,∑ j : Fin 120,((blockDeviationMatrix B i j)^2-blockDeviationMatrix B i j) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  rw [h1,h2]
  exact (actual_trace_transfer B h).symm

theorem actual_signed_global_real (B : Family 120) (h : IsCovering B) :
    (∑ p∈orderedPairs (univ : Finset Point),(orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ))=
     182*1560+∑ q : Fin 120×Fin 120,(26+(orderedBlockDev B q:ℝ))*twiceTriR (orderedBlockDev B q) := by
  have hint := actual_global_signed_identity B h
  have hh : (∑ p∈orderedPairs (univ : Finset Point),(orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ))=
     182*1560+∑ q : Fin 120×Fin 120,(26+(orderedBlockDev B q:ℝ))*(orderedBlockDev B q:ℝ)*((orderedBlockDev B q:ℝ)-1) := by exact_mod_cast hint
  rw [hh]
  have hq : (∑ q : Fin 120×Fin 120,(26+(orderedBlockDev B q:ℝ))*(orderedBlockDev B q:ℝ)*((orderedBlockDev B q:ℝ)-1))=
      ∑ q : Fin 120×Fin 120,(26+(orderedBlockDev B q:ℝ))*twiceTriR (orderedBlockDev B q) := by
    apply sum_congr rfl
    intro q hq
    unfold twiceTriR
    ring
  rw [hq]

-- All actual geometric issues are isolated in these three inequalities.
-- The conclusion needs no additional geometry or external certificates.
theorem actual_charge_forces_all_deviations (B : Family 120) (h : IsCovering B)
    (J : Point×Point→ℝ)
    (halloc :
      (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
        (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)) ≤
      (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),J p)+
        ∑ q : Fin 120×Fin 120,(34+(orderedBlockDev B q:ℝ))*twiceTriR (orderedBlockDev B q))
    (hcap : ∀ p∈orderedPairs (univ : Finset Point),0<ordPointExcess B p →
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)+J p ≤
      182*(ordPointExcess B p:ℝ)-8*twiceTriR (ordPointExcess B p))
    (hstrict : ∀ p∈orderedPairs (univ : Finset Point),2≤ordPointExcess B p →
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)+J p <
      182*(ordPointExcess B p:ℝ)-8*twiceTriR (ordPointExcess B p)) :
    (∀ p∈orderedPairs (univ : Finset Point),ordPointExcess B p=0 ∨ ordPointExcess B p=1) ∧
      ∀ q : Fin 120×Fin 120,orderedBlockDev B q=0 ∨ orderedBlockDev B q=1 := by
  classical
  obtain ⟨hf,hd⟩ := global_charge_equality_forces (orderedPairs (univ : Finset Point))
    (univ : Finset (Fin 120×Fin 120)) (ordPointExcess B) (orderedBlockDev B)
    (fun p=>(orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)) J
    (fun p _=>ordPointExcess_nonneg B h p) (actual_ordered_point_excess_sum B h)
    (actual_ordered_trace_scaled B h) (actual_signed_global_real B h)
    halloc hcap hstrict
  refine ⟨hf,?_⟩
  intro q
  exact hd q (Finset.mem_univ q)
#print axioms actual_charge_forces_all_deviations
end DotLean001
