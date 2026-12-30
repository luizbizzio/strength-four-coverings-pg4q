import DotLean003.CompressionArithmetic
import DotLean003.SpectralIncidence

/-! This module derives the hypotheses of the algebraic compression lemma
from the actual spectral quadratic bound on the block deviation matrix,
without making an extra sign or operator-norm assumption. -/

namespace DotLean003
namespace Compression
open Finset Matrix
open scoped BigOperators
set_option maxHeartbeats 2000000

/-- Extend the PSD determinant argument to the diagonal endpoint a=r. -/
theorem determinant_of_psd_weak {r a b c : ℝ} (ha : a ≤ r)
    (hpsd : ∀ x y : ℝ, 0 ≤ (r-a)*x^2-2*b*x*y+(r-c)*y^2) :
    b^2 ≤ (r-a)*(r-c) := by
  by_cases he : a=r
  · have hh := hpsd ((r-c+1)/2) b
    rw [he] at hh ⊢
    nlinarith only [hh]
  · exact determinant_of_psd (lt_of_le_of_ne ha he) hpsd

/-- A symmetric 2x2 matrix whose quadratic form is bounded in both
directions has the first-column norm bound and upper PSD determinant bound.
This derivation is independent of any spectral theorem for the 2x2 matrix. -/
theorem matrix_conditions {r a b c : ℝ} (hr : 0 ≤ r)
    (hquad : ∀ x y : ℝ,
       -r*(x^2+y^2) ≤ a*x^2+2*b*x*y+c*y^2 ∧
       a*x^2+2*b*x*y+c*y^2 ≤ r*(x^2+y^2)) :
    -r ≤ a ∧ a ≤ r ∧ a^2+b^2 ≤ r^2 ∧ b^2 ≤ (r-a)*(r-c) := by
  have ha := hquad 1 0
  norm_num at ha
  have hupper : ∀ x y : ℝ, 0 ≤ (r-a)*x^2-2*b*x*y+(r-c)*y^2 := by
    intro x y
    have hh := (hquad x y).2
    nlinarith only [hh]
  have hlower : ∀ x y : ℝ, 0 ≤ (r-(-a))*x^2-2*(-b)*x*y+(r-(-c))*y^2 := by
    intro x y
    have hh := (hquad x y).1
    nlinarith only [hh]
  have hD := determinant_of_psd_weak ha.2 hupper
  have hD' := determinant_of_psd_weak (a := -a) (b := -b) (c := -c)
    (show -a ≤ r by linarith only [ha.1]) hlower
  refine ⟨ha.1,ha.2,?_,hD⟩
  by_cases hcase : -a ≤ c
  · have hp := mul_le_mul_of_nonneg_left
      (show r-c ≤ r+a by linarith only [hcase])
      (sub_nonneg.mpr ha.2)
    nlinarith only [hD,hp]
  · have hp := mul_le_mul_of_nonneg_left
      (show r+c ≤ r-a by linarith only [lt_of_not_ge hcase])
      (show 0 ≤ r+a by linarith only [ha.1])
    nlinarith only [hD',hp]

section FiniteCompression
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bilinear (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*x i*y j

def rectSum (A : Matrix ι ι ℝ) (U V : Finset ι) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ V, A i j

theorem bilinear_add_left (A : Matrix ι ι ℝ) (x y z : ι→ℝ) :
    bilinear A (fun i=>x i+y i) z = bilinear A x z+bilinear A y z := by
  simp only [bilinear,mul_add,add_mul,sum_add_distrib]

theorem bilinear_add_right (A : Matrix ι ι ℝ) (x y z : ι→ℝ) :
    bilinear A x (fun i=>y i+z i) = bilinear A x y+bilinear A x z := by
  simp only [bilinear,mul_add,sum_add_distrib]

theorem bilinear_mul_left (A : Matrix ι ι ℝ) (x y : ι→ℝ) (s : ℝ) :
    bilinear A (fun i=>s*x i) y = s*bilinear A x y := by
  unfold bilinear
  have ht (i j : ι) : A i j*(s*x i)*y j=s*(A i j*x i*y j) := by ring
  simp_rw [ht,←mul_sum]

theorem bilinear_mul_right (A : Matrix ι ι ℝ) (x y : ι→ℝ) (s : ℝ) :
    bilinear A x (fun i=>s*y i) = s*bilinear A x y := by
  unfold bilinear
  have ht (i j : ι) : A i j*x i*(s*y j)=s*(A i j*x i*y j) := by ring
  simp_rw [ht,←mul_sum]

theorem bilinear_indicators (A : Matrix ι ι ℝ) (U V : Finset ι) :
    bilinear A (indicatorReal U) (indicatorReal V) = rectSum A U V := by
  unfold bilinear rectSum indicatorReal
  have ht (i j : ι) :
      A i j*(if i∈U then (1:ℝ) else 0)*(if j∈V then (1:ℝ) else 0)=
      if i∈U then (if j∈V then A i j else 0) else 0 := by
    by_cases hi : i∈U <;> by_cases hj : j∈V <;> simp [hi,hj]
  simp_rw [ht]
  have hh (i : ι) : (∑ j : ι, if i∈U then (if j∈V then A i j else 0) else 0) =
      if i∈U then ∑ j∈V,A i j else 0 := by
    by_cases hi : i∈U
    · simp [hi,←sum_filter]
    · simp [hi]
  simp_rw [hh,←sum_filter]
  simp

theorem rect_sum_symmetric (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j=A j i)
    (U V : Finset ι) : rectSum A U V = rectSum A V U := by
  unfold rectSum
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  exact hA i j

def mix (U V : Finset ι) (s t : ℝ) : ι→ℝ :=
  fun i => s*indicatorReal U i + t*indicatorReal V i

theorem quad_mix (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j=A j i)
    (U V : Finset ι) (s t : ℝ) :
    quad A (mix U V s t) = rectSum A U U*s^2 +
       2*rectSum A U V*s*t + rectSum A V V*t^2 := by
  change bilinear A (mix U V s t) (mix U V s t) = _
  unfold mix
  rw [bilinear_add_left, bilinear_add_right, bilinear_add_right]
  simp_rw [bilinear_mul_left,bilinear_mul_right,bilinear_indicators]
  rw [rect_sum_symmetric A hA V U]
  ring

theorem norm_mix (U V : Finset ι) (hUV : Disjoint U V) (s t : ℝ) :
    normSq (mix U V s t) = (U.card:ℝ)*s^2+(V.card:ℝ)*t^2 := by
  unfold normSq mix indicatorReal
  have ht (i : ι) :
      (s*(if i∈U then (1:ℝ) else 0)+t*(if i∈V then (1:ℝ) else 0))^2 =
      (if i∈U then s^2 else 0)+(if i∈V then t^2 else 0) := by
    by_cases hu : i∈U
    · have hv : i∉V := fun hv=>disjoint_left.mp hUV hu hv
      simp [hu,hv]
    · by_cases hv : i∈V <;> simp [hu,hv]
  simp_rw [ht,sum_add_distrib,←sum_filter]
  simp [nsmul_eq_mul]

theorem mix_ones_union (U V : Finset ι) (hUV : Disjoint U V) :
    mix U V 1 1 = indicatorReal (U∪V) := by
  funext i
  unfold mix indicatorReal
  by_cases hu : i∈U
  · have hv : i∉V := fun hv=>disjoint_left.mp hUV hu hv
    simp [hu,hv]
  · by_cases hv : i∈V <;> simp [hu,hv]

/-- Rectangular sum decomposition for a disjoint retained/new split. -/
theorem rect_union (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j=A j i)
    (U V : Finset ι) (hUV : Disjoint U V) :
    rectSum A (U∪V) (U∪V) = rectSum A U U+2*rectSum A U V+rectSum A V V := by
  have h := quad_mix A hA U V 1 1
  rw [mix_ones_union U V hUV,quad_indicator] at h
  simpa [rectSum] using h

/-- Evaluate the spectral quadratic bound on a linear combination of
normalized, disjoint indicators. -/
theorem normalized_mix_data (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j=A j i)
    (U V : Finset ι) (hUV : Disjoint U V) (hU : 0 < (U.card:ℝ))
    (hV : 0 < (V.card:ℝ)) (s t : ℝ) :
    normSq (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) =
      s^2+t^2 ∧
    quad A (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) =
      (rectSum A U U/(U.card:ℝ))*s^2+
      2*(rectSum A U V/(Real.sqrt (U.card:ℝ)*Real.sqrt (V.card:ℝ)))*s*t+
      (rectSum A V V/(V.card:ℝ))*t^2 := by
  have hu : Real.sqrt (U.card:ℝ)^2=(U.card:ℝ) := Real.sq_sqrt hU.le
  have hv : Real.sqrt (V.card:ℝ)^2=(V.card:ℝ) := Real.sq_sqrt hV.le
  constructor
  · rw [norm_mix U V hUV,div_pow,div_pow,hu,hv]
    field_simp [ne_of_gt hU,ne_of_gt hV]
    <;> ring
  · rw [quad_mix A hA,div_pow,div_pow,hu,hv]
    field_simp [ne_of_gt hU,ne_of_gt hV,ne_of_gt (Real.sqrt_pos.2 hU),
      ne_of_gt (Real.sqrt_pos.2 hV)] <;> ring

/-- Compression follows directly from a symmetric matrix's two-sided
quadratic bounds; no omitted proof obligations about normalized indicators
or the first-column norm are hidden in the statement. -/
theorem compress_rect_from_quadratic (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j=A j i)
    (R : ℝ) (hR : 0 < R)
    (hquad : ∀ z : ι→ℝ, -R*normSq z ≤ quad A z ∧ quad A z ≤ R*normSq z)
    (U V : Finset ι) (hUV : Disjoint U V)
    (hV : 0 < (V.card:ℝ)) (hUVcard : (V.card:ℝ)<(U.card:ℝ))
    (aStar : ℝ)
    (hα : rectSum A U U/(U.card:ℝ) ≤ aStar)
    (ht : aStar < R*((U.card:ℝ)-(V.card:ℝ))/((U.card:ℝ)+(V.card:ℝ))) :
    rectSum A (U∪V) (U∪V)/2 ≤
      ((U.card:ℝ)-(V.card:ℝ))*aStar/2+
      Real.sqrt ((U.card:ℝ)*(V.card:ℝ)*(R^2-aStar^2)) := by
  let n : ℝ := U.card
  let m : ℝ := V.card
  let a := rectSum A U U/n
  let b := rectSum A U V/(Real.sqrt n*Real.sqrt m)
  let c := rectSum A V V/m
  have hn : 0 < n := lt_trans hV hUVcard
  have hm : 0 < m := hV
  have hcQuad : ∀ s t : ℝ,
      -R*(s^2+t^2) ≤ a*s^2+2*b*s*t+c*t^2 ∧
      a*s^2+2*b*s*t+c*t^2 ≤ R*(s^2+t^2) := by
    intro s t
    have h := hquad (mix U V (s/Real.sqrt n) (t/Real.sqrt m))
    have he := normalized_mix_data A hA U V hUV hn hm s t
    change -R*normSq (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) ≤ quad A (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) ∧
      quad A (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) ≤ R*normSq (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) at h
    rw [he.1,he.2] at h
    exact h
  have hconditions := matrix_conditions hR.le hcQuad
  have hcmp := compression_bound (r:=R) (n:=n) (m:=m)
    hR hm hUVcard hα hconditions.1 ht hconditions.2.2.1 hconditions.2.2.2
  have he1 : n*a=rectSum A U U := by
    dsimp [a]
    field_simp [ne_of_gt hn] <;> ring
  have he2 : Real.sqrt (n*m)*b=rectSum A U V := by
    dsimp [b]
    rw [Real.sqrt_mul hn.le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hn),ne_of_gt (Real.sqrt_pos.2 hm)] <;> ring
  have he3 : m*c=rectSum A V V := by
    dsimp [c]
    field_simp [ne_of_gt hm] <;> ring
  rw [rect_union A hA U V hUV]
  change (rectSum A U U+2*rectSum A U V+rectSum A V V)/2 ≤
    (n-m)*aStar/2+Real.sqrt (n*m*(R^2-aStar^2))
  nlinarith only [hcmp,he1,he2,he3]

/-- The actual block-deviation compression for a verified regular covering. -/
theorem covering_compression {q : ℕ} (hq : 4 ≤ q)
    (B : Spectral.Family q) (hB : Spectral.Regular q B)
    (U V : Finset (Spectral.Pt q)) (hUV : Disjoint U V)
    (hV : 0 < (V.card:ℝ)) (hUVcard : (V.card:ℝ)<(U.card:ℝ))
    (aStar : ℝ)
    (hα : 2*Spectral.d B U/(U.card:ℝ) ≤ aStar)
    (ht : aStar < (r q:ℝ)*((U.card:ℝ)-(V.card:ℝ))/((U.card:ℝ)+(V.card:ℝ))) :
    Spectral.d B (U∪V) ≤ ((U.card:ℝ)-(V.card:ℝ))*aStar/2 +
      Real.sqrt ((U.card:ℝ)*(V.card:ℝ)*((r q:ℝ)^2-aStar^2)) := by
  have hr : 0 < (r q:ℝ) := by unfold r; push_cast; positivity
  have hα' : rectSum (Spectral.Delta B) U U/(U.card:ℝ) ≤ aStar := by
    unfold Spectral.d at hα
    have h : rectSum (Spectral.Delta B) U U=2*((∑ i∈U,∑ j∈U,Spectral.Delta B i j)/2) := by
      unfold rectSum
      ring
    rw [h]
    exact hα
  exact compress_rect_from_quadratic (Spectral.Delta B)
    (Spectral.block_deviation_symmetric B) (r q:ℝ) hr
    (fun z=>Spectral.actual_block_quadratic_bound hq B hB z)
    U V hUV hV hUVcard aStar hα' ht

end FiniteCompression
#print axioms matrix_conditions
#print axioms covering_compression
end Compression
end DotLean003
