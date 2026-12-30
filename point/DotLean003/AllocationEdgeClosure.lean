import DotLean003.AllocationEdgeTable
namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

section
variable {E A : Type*} [DecidableEq E] [DecidableEq A]

theorem weight_positive_from_cross (s : Finset E) (delta : E→ℤ) (B : ℝ)
    (hcard : 0<s.card) (hB : (s.card:ℝ)<B)
    (hcross : B≤∑ e∈s,(delta e:ℝ)) :
    0<∑ e∈s,positiveWeight (delta e) := by
  have h := positive_weight_lower_bound s delta B hcard hB.le hcross
  have hp : 0<(s.card:ℝ) := by exact_mod_cast hcard
  have hBp : 0<B := hp.trans hB
  have hsub : 0<B-(s.card:ℝ) := sub_pos.mpr hB
  exact (show 0<B*(B-s.card)/(2*s.card) by positivity).trans_le h

theorem edge_allocation_mass_for_source (q d : ℝ) (edges : Finset E) (delta : E→ℤ)
    (htype :
      (q=4 ∧ edges.card=4 ∧ d≤7 ∧ 75≤∑ e∈edges,(delta e:ℝ)) ∨
      (q=4 ∧ edges.card=9 ∧ d≤1 ∧ 55≤∑ e∈edges,(delta e:ℝ)) ∨
      (q=5 ∧ edges.card=4 ∧ d≤2 ∧ 174≤∑ e∈edges,(delta e:ℝ))) :
    ∑ e∈edges,allocation edges (fun j=>positiveWeight (delta j)) d e = d := by
  apply allocation_preserves_mass
  rcases htype with ⟨_,hc,_,hs⟩ | ⟨_,hc,_,hs⟩ | ⟨_,hc,_,hs⟩
  · exact ne_of_gt (weight_positive_from_cross edges delta 75 (by omega) (by norm_num [hc]) hs)
  · exact ne_of_gt (weight_positive_from_cross edges delta 55 (by omega) (by norm_num [hc]) hs)
  · exact ne_of_gt (weight_positive_from_cross edges delta 174 (by omega) (by norm_num [hc]) hs)

theorem edge_allocation_zero_if_small (edges : Finset E) (delta : E→ℤ)
    (d : ℝ) (e : E) (h : delta e<2) :
    allocation edges (fun j=>positiveWeight (delta j)) d e = 0 := by
  simp only [allocation,positiveWeight,if_neg (not_le_of_gt h),mul_zero,zero_div,ite_self]

/-- Full weighted comparison for one block-pair recipient. The source type
condition is exactly the three possible tight-side types in Table 4. The
count bound is across all types simultaneously (not a count per type). -/
theorem edge_incoming_strict (q : ℝ) (hq : 4≤q)
    (sources : Finset A) (edges : A→Finset E) (delta : E→ℤ) (d : A→ℝ)
    (hcount : (sources.card:ℝ)≤block q^2/2)
    (hd : ∀ a∈sources,0≤d a)
    (htype : ∀ a∈sources,
      (q=4 ∧ (edges a).card=4 ∧ d a≤7 ∧ 75≤∑ e∈edges a,(delta e:ℝ)) ∨
      (q=4 ∧ (edges a).card=9 ∧ d a≤1 ∧ 55≤∑ e∈edges a,(delta e:ℝ)) ∨
      (q=5 ∧ (edges a).card=4 ∧ d a≤2 ∧ 174≤∑ e∈edges a,(delta e:ℝ)))
    (e : E) (he : 2≤delta e) (hin : ∀ a∈sources,e∈edges a) :
    ∑ a∈sources,allocation (edges a) (fun j=>positiveWeight (delta j)) (d a) e
      < (2*rad q+(delta e:ℝ))*T (delta e) := by
  let ratio : A→ℝ := fun a => d a/(∑ j∈edges a,positiveWeight (delta j))
  have hq0 : 0≤q := by linarith
  have hrp : 0<rad q := by unfold rad; positivity
  have hbp : 0<block q := by unfold block; positivity
  have hn : 0<block q^2/2 := by positivity
  have hbound (a : A) (ha : a∈sources) : ratio a*(block q^2/2) ≤ 38 :=
    source_ratio_all_types q (edges a) delta (d a) (hd a ha) (htype a ha)
  have hc := joint_coefficient_bound sources ratio (block q^2/2) 38
    (positiveWeight (delta e)) hn hcount (by norm_num) (positiveWeight_nonneg _) hbound
  have heq : (∑ a∈sources,allocation (edges a) (fun j=>positiveWeight (delta j)) (d a) e) =
      ∑ a∈sources,ratio a*positiveWeight (delta e) := by
    apply sum_congr rfl
    intro a ha
    simp [allocation,hin a ha,ratio]
    <;> ring
  rw [←heq] at hc
  have hC : (38:ℝ)<2*rad q+2 := by
    unfold rad
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0≤q+4 by linarith)]
  exact positive_dev_capacity_strict he hC _ hc

end
#print axioms edge_allocation_mass_for_source
#print axioms edge_incoming_strict
end
end DotLean003.Allocation
