import DotLean003.AllocationArithmetic
namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

def T (d : ℝ) : ℝ := d*(d-1)/2

def positiveWeight (d : ℤ) : ℝ := if 2 ≤ d then T d else 0

theorem positiveWeight_nonneg (d : ℤ) : 0 ≤ positiveWeight d := by
  unfold positiveWeight T
  split
  · have h : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast ‹2≤d›
    have h0 : 0 ≤ (d:ℝ) := by linarith
    have h1 : 0 ≤ (d:ℝ)-1 := by linarith
    positivity
  · simp

theorem positiveWeight_trunc (d : ℤ) :
    positiveWeight d = T ((max d 0 : ℤ):ℝ) := by
  unfold positiveWeight
  by_cases h : 2 ≤ d
  · have h0 : 0 ≤ d := by omega
    simp [h,max_eq_left h0]
  · simp only [if_neg h]
    by_cases h1 : d = 1
    · subst d
      norm_num [T]
    · have h0 : d ≤ 0 := by omega
      simp [max_eq_right h0,T]

theorem positiveWeight_pos {d : ℤ} (h : 2 ≤ d) : 0 < positiveWeight d := by
  rw [positiveWeight,if_pos h]
  have hR : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast h
  have h0 : 0 < (d:ℝ) := by linarith
  have h1 : 0 < (d:ℝ)-1 := by linarith
  unfold T
  positivity

/-- The negative deviations are discarded before applying Cauchy. -/
theorem positive_weight_lower_bound {E : Type*} [DecidableEq E]
    (edges : Finset E) (delta : E → ℤ) (B : ℝ)
    (hedges : 0 < edges.card) (hB : (edges.card:ℝ) ≤ B)
    (hs : B ≤ ∑ e∈edges,(delta e:ℝ)) :
    B*(B-edges.card)/(2*edges.card) ≤ ∑ e∈edges,positiveWeight (delta e) := by
  let b : E → ℝ := fun e => ((max (delta e) 0 : ℤ):ℝ)
  have htrunc : (∑ e∈edges,(delta e:ℝ)) ≤ ∑ e∈edges,b e := by
    apply sum_le_sum
    intro e he
    unfold b
    exact_mod_cast (le_max_left (delta e) 0)
  have hh := weight_lower_bound edges b B hedges hB (hs.trans htrunc)
  simp only [positiveWeight_trunc,T]
  exact hh

section Charge
variable {E : Type*} [DecidableEq E]

def allocation (edges : Finset E) (w : E → ℝ) (d : ℝ) (e : E) : ℝ :=
  if e∈edges then d*w e/(∑ f∈edges,w f) else 0

/-- No source contribution disappears in the edge allocation. -/
theorem allocation_preserves_mass (edges : Finset E) (w : E → ℝ) (d : ℝ)
    (hW : (∑ f∈edges,w f) ≠ 0) :
    (∑ e∈edges,allocation edges w d e)=d := by
  calc
    _ = ∑ e∈edges,d*w e/(∑ f∈edges,w f) := by
      apply sum_congr rfl
      intro e he
      simp [allocation,he]
    _ = _ := by
      rw [←sum_div,←mul_sum]
      field_simp [hW]

theorem allocation_nonneg (edges : Finset E) (w : E → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hw : ∀ e∈edges,0 ≤ w e) (e : E) :
    0 ≤ allocation edges w d e := by
  unfold allocation
  split
  · exact div_nonneg (mul_nonneg hd (hw e ‹e∈edges›)) (sum_nonneg hw)
  · simp

/-- Bound all incoming types jointly using a single count of source pairs. -/
theorem joint_coefficient_bound {A : Type*} [DecidableEq A] (sources : Finset A)
    (ratio : A → ℝ) (n C w : ℝ) (hn : 0 < n)
    (hcount : (sources.card:ℝ) ≤ n) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hRatio : ∀ a∈sources, ratio a*n ≤ C) :
    ∑ a∈sources,ratio a*w ≤ C*w := by
  have hr : (∑ a∈sources,ratio a)*n ≤ (sources.card:ℝ)*C := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _a∈sources,C := sum_le_sum hRatio
      _ = _ := by simp [nsmul_eq_mul]
  have hrc := hr.trans (mul_le_mul_of_nonneg_right hcount hC)
  have hle : ∑ a∈sources,ratio a ≤ C := by
    by_contra! hbad
    have hh := mul_lt_mul_of_pos_right hbad hn
    linarith
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right hle hw

theorem positive_dev_capacity_strict {d : ℤ} {r C : ℝ}
    (hd : 2 ≤ d) (hC : C < 2*r+2) (amount : ℝ)
    (hAmount : amount ≤ C*positiveWeight d) :
    amount < (2*r+(d:ℝ))*T d := by
  have hR : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have h := positiveWeight_pos hd
  rw [positiveWeight,if_pos hd] at h hAmount
  exact hAmount.trans_lt (mul_lt_mul_of_pos_right (by linarith) h)

/-- Negative deviation carries no incoming charge and consumes strictly
positive signed-count remainder. -/
theorem neg_dev_remainder_strict {d : ℤ} {r : ℝ}
    (hd : d<0) (hr : 0<r) (hbound : -(r:ℝ) ≤ (d:ℝ)) :
    0 < (2*r+(d:ℝ))*T d := by
  have hdR : (d:ℝ)<0 := by exact_mod_cast hd
  have h1 : 0<2*r+(d:ℝ) := by linarith
  have h2 : 0 < -(d:ℝ) := by linarith
  have h3 : 0 < 1-(d:ℝ) := by linarith
  have hT : 0<T d := by
    unfold T
    have hp := mul_pos h2 h3
    nlinarith
  exact mul_pos h1 hT

end Charge

#print axioms positive_weight_lower_bound
#print axioms allocation_preserves_mass
#print axioms joint_coefficient_bound
#print axioms positive_dev_capacity_strict
#print axioms neg_dev_remainder_strict
end
end DotLean003.Allocation
