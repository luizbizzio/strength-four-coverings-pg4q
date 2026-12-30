import Mathlib

namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

def ell (q : ℝ) := q+1
def rad (q : ℝ) := q^2+q+1
def block (q : ℝ) := q*rad q+1
def vol (q : ℝ) := q*block q
def tail (q : ℝ) := (q-1)*q^2+ell q
def linePairs (q : ℝ) := q*ell q/2
def overlapCap (q : ℝ) := 2*q+1
def poly (q X : ℝ) := (ell q)^2 + (ell q-q^2)*X + X^2
def crossBound (q h X : ℝ) := (q^3+q^2)*h-ell q-(X-h)-(rad q-1)*h^2
def edgeWeight (q h X : ℝ) :=
  crossBound q h X * (crossBound q h X-h^2) / (2*h^2)

/-- The overlap double count expands exactly to the cross-edge lower bound. -/
theorem crossBound_identity (q h X : ℝ) :
    ell q*(vol q-ell q)-(block q-ell q)*(rad q-h)-(X-h)-(rad q-1)*h^2
    = crossBound q h X := by
  unfold crossBound vol block rad ell
  ring

/-- With one omitted label, a chosen tight side contradicts the spectral bound. -/
theorem cross_one_impossible {q X : ℝ} (hq : 4 ≤ q) (hX : X ≤ 2) :
    rad q < crossBound q 1 X := by
  have hq0 : 0 ≤ q := by linarith
  have hn : 0 ≤ (q-4)*(q^2+3*q+9) :=
    mul_nonneg (by linarith) (by positivity)
  unfold crossBound rad ell
  nlinarith

theorem poly_one (q : ℝ) : poly q 1 = 3*ell q := by
  unfold poly ell
  ring

theorem poly_two_le_three_ell {q : ℝ} (hq : 4 ≤ q) :
    poly q 2 ≤ 3*ell q := by
  have hn : 0 ≤ (q-4)*(q+3) :=
    mul_nonneg (by linarith) (by linarith)
  unfold poly ell
  nlinarith

theorem source_h1_bound {q X d : ℝ} (hq : 4 ≤ q)
    (hX : X = 1 ∨ X = 2) (hd : d ≤ poly q X) : d ≤ 3*ell q := by
  rcases hX with h | h
  · rw [h, poly_one] at hd
    exact hd
  · rw [h] at hd
    exact hd.trans (poly_two_le_three_ell hq)

theorem poly_four_two : poly 4 2 = 7 := by norm_num [poly,ell]
theorem poly_four_three : poly 4 3 = 1 := by norm_num [poly,ell]
theorem poly_five_two : poly 5 2 = 2 := by norm_num [poly,ell]

theorem cross_four_two : crossBound 4 2 2 = 75 := by
  norm_num [crossBound,rad,ell]
theorem cross_four_three : crossBound 4 3 3 = 55 := by
  norm_num [crossBound,rad,ell]
theorem cross_five_two : crossBound 5 2 2 = 174 := by
  norm_num [crossBound,rad,ell]

theorem weight_four_two : edgeWeight 4 2 2 = 5325/8 := by
  norm_num [edgeWeight,cross_four_two]
theorem weight_four_three : edgeWeight 4 3 3 = 1265/9 := by
  norm_num [edgeWeight,cross_four_three]
theorem weight_five_two : edgeWeight 5 2 2 = 7395/2 := by
  norm_num [edgeWeight,cross_five_two]

/-- Table 4 coefficients after joint orientation counting. -/
theorem coefficient_four_two : block 4^2*7/(2*edgeWeight 4 2 2) ≤ 38 := by
  norm_num [block,rad,weight_four_two]
theorem coefficient_four_three : block 4^2*1/(2*edgeWeight 4 3 3) ≤ 26 := by
  norm_num [block,rad,weight_four_three]
theorem coefficient_five_two : block 5^2*2/(2*edgeWeight 5 2 2) ≤ 7 := by
  norm_num [block,rad,weight_five_two]

theorem orientation_slots_bound (u k : ℝ) : 2*u*(k-u) ≤ k^2/2 := by
  nlinarith [sq_nonneg (k-2*u)]

theorem quadratic_increasing_above_slots {s B n : ℝ}
    (hn : 0 < n) (hB : n ≤ B) (hs : B ≤ s) :
    B*(B-n)/(2*n) ≤ s*(s-n)/(2*n) := by
  have hh : 0 ≤ (s-B)*(s+B-n) :=
    mul_nonneg (sub_nonneg.mpr hs) (by linarith)
  exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)

/-- From actual finite Cauchy (provided below), lower-bound truncated edge weight. -/
theorem weight_from_moments {s B n W : ℝ} (hn : 0 < n)
    (hB : n ≤ B) (hs : B ≤ s) (hc : s^2 ≤ n*(2*W+s)) :
    B*(B-n)/(2*n) ≤ W := by
  calc
    _ ≤ s*(s-n)/(2*n) := quadratic_increasing_above_slots hn hB hs
    _ ≤ W := by
      apply (div_le_iff₀ (by linarith : 0 < 2*n)).2
      nlinarith

/-- Reused generic Cauchy proof from verified C120 source. -/
theorem finite_cauchy_squares {α : Type*} [DecidableEq α]
    (s : Finset α) (v : α→ℝ) :
  (∑ x∈s,v x)^2 ≤ (s.card:ℝ)*(∑ x∈s,(v x)^2) := by
  have hnon : 0 ≤ ∑ i∈s,∑ j∈s,(v i-v j)^2 :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg _))
  have he : (∑ i∈s,∑ j∈s,(v i-v j)^2) =
      2*(s.card:ℝ)*(∑ i∈s,(v i)^2)-2*(∑ i∈s,v i)^2 := by
    have hterm : ∀ i j, (v i-v j)^2 = (v i)^2+(v j)^2-2*v i*v j := by intro i j; ring
    simp_rw [hterm,sum_sub_distrib,sum_add_distrib]
    have h1 : (∑ i∈s,∑ j∈s,(v i)^2) = (s.card:ℝ)*(∑ i∈s,(v i)^2) := by
      simp [nsmul_eq_mul,mul_sum]
    have h2 : (∑ i∈s,∑ j∈s,(v j)^2) = (s.card:ℝ)*(∑ i∈s,(v i)^2) := by
      simp [nsmul_eq_mul]
    have h3 : (∑ i∈s,∑ j∈s,2*v i*v j) = 2*(∑ i∈s,v i)^2 := by
      calc
        _ = ∑ i∈s,(2*v i)*(∑ j∈s,v j) := by
          apply sum_congr rfl
          intro i hi
          rw [mul_sum]
        _ = _ := by rw [←sum_mul,←mul_sum]; ring
    rw [h1,h2,h3]
    ring
  rw [he] at hnon
  linarith

/-- A nonnegative truncated moment sum on finite cross edges. -/
theorem weight_lower_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (b : α → ℝ) (B : ℝ)
    (hs : 0 < s.card) (hB : (s.card:ℝ) ≤ B) (hb : B ≤ ∑ e∈s,b e) :
    B*(B-s.card)/(2*s.card) ≤ ∑ e∈s,(b e*(b e-1)/2) := by
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast hs
  apply weight_from_moments hpos hB hb
  have hc := finite_cauchy_squares s b
  have hterm (e : α) : (b e)^2 = 2*(b e*(b e-1)/2)+b e := by ring
  simp_rw [hterm, sum_add_distrib, ←mul_sum] at hc
  exact hc

/-- Core overlap bound used to limit coexistence of incoming core charges. -/
theorem overlap_cap_ratio {q : ℝ} (hq : 4 ≤ q) :
    7*overlapCap q ≤ 3*rad q := by
  have hn : 0 ≤ (q-4)*(3*q+1) := mul_nonneg (by linarith) (by linarith)
  unfold overlapCap rad
  nlinarith

theorem two_cores_min_excess {q f : ℝ} (hq : 4 ≤ q)
    (hf : rad q-overlapCap q ≤ f) : 12 ≤ f := by
  have h : 0 ≤ (q-4)*(q+3) := mul_nonneg (by linarith) (by linarith)
  unfold rad overlapCap at hf
  nlinarith

theorem no_transfer_small_excess {q : ℝ} (hq : 4 ≤ q) :
    overlapCap q < rad q-5 := by
  have hn : 0 ≤ (q-4)*(q+3) := mul_nonneg (by linarith) (by linarith)
  unfold overlapCap rad
  nlinarith

theorem core_count_le_eight {r L c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hL : 7*L ≤ 3*r)
    (hbound : c^2*r/2 ≤ c*r+c*(c-1)*L) : c ≤ 8 := by
  have h0 : 0 < r/2-L := by linarith
  have he : c*(c*(r/2-L)-(r-L)) ≤ 0 := by nlinarith
  have h1 : c*(r/2-L) ≤ r-L := by
    by_contra! hh
    have hh' := mul_pos hc (sub_pos.mpr hh)
    linarith
  have h2 : r-L ≤ 8*(r/2-L) := by linarith
  by_contra! hc'
  have hz := mul_pos (sub_pos.mpr hc') h0
  nlinarith

/-- Core per-recipient cost is strictly smaller than r²/2. -/
theorem one_core_cost_lt {q : ℝ} (hq : 4 ≤ q) :
    (linePairs q-1)*rad q < (rad q)^2/2 := by
  have hq0 : 0 ≤ q := by linarith
  have hp : 0 < rad q := by unfold rad; positivity
  have he : (rad q)/2 - (linePairs q-1) = 3/2 := by
    unfold rad linePairs ell; ring
  have hc : linePairs q-1 < rad q/2 := by linarith
  calc
    _ < (rad q/2)*rad q := mul_lt_mul_of_pos_right hc hp
    _ = _ := by ring

theorem equal_core_share_le {M P d r : ℝ}
    (hP : 1 ≤ P) (hM : P ≤ M) (hd0 : 0 ≤ d) (hd : d ≤ r) :
    (M-P)*d/P ≤ (M-1)*r := by
  have hp : 0 < P := by linarith
  have hr : 0 ≤ r := hd0.trans hd
  have h₁ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hM)
  have h₂ : (M-P)*r ≤ (M-1)*r :=
    mul_le_mul_of_nonneg_right (by linarith) hr
  have h₃ : (M-1)*r ≤ (M-1)*r*P := by
    have hpos : 0 ≤ (M-1)*r := mul_nonneg (by linarith) hr
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr hP)]
  exact (div_le_iff₀ hp).2 (h₁.trans (h₂.trans h₃))

/-- The bound from Lemma 6.1 uses strict integer witness exclusion. -/
theorem orientation_amount_strict {q f : ℝ} (hq : 4 ≤ q) (hf : 0 ≤ f) :
    3*ell q/2 * ((tail q+(block q-2)*f)/(q^2-3))
      < (rad q)^2/2*(3*(f+1)/13) := by
  have hq0 : 0 < q := by linarith
  have he : 0 < ell q := by unfold ell; linarith
  have hr : 0 < rad q := by unfold rad; positivity
  have hQ : 13 ≤ q^2-3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+4 by linarith)]
  have hQp : 0 < q^2-3 := by linarith
  have hD : tail q < q*rad q := by
    unfold tail ell rad
    nlinarith
  have hK : block q-2 < q*rad q := by unfold block; linarith
  have hN : tail q+(block q-2)*f < q*rad q*(f+1) := by
    have h := mul_le_mul_of_nonneg_right (le_of_lt hK) hf
    nlinarith
  have hp : 0 ≤ q*rad q*(f+1) := by positivity
  have h₁ : ((tail q+(block q-2)*f)/(q^2-3)) <
      (q*rad q*(f+1))/13 := by
    calc
      _ < (q*rad q*(f+1))/(q^2-3) :=
        div_lt_div_of_pos_right hN hQp
      _ ≤ _ := div_le_div_of_nonneg_left hp (by norm_num) hQ
  have h₂ := mul_lt_mul_of_pos_left h₁ (by linarith : 0 < 3*ell q/2)
  have hdiff : 0 < 3*rad q*(f+1)/26 := by positivity
  have hid : 3*ell q/2 * (q*rad q*(f+1)/13) =
      (rad q)^2/2*(3*(f+1)/13) - 3*rad q*(f+1)/26 := by
    unfold ell rad
    ring
  rw [hid] at h₂
  linarith

/-- The no-core and one-core cases in Proposition 6.3. -/
theorem no_core_linear {f : ℝ} (hf : 2 ≤ f) : 3*(f+1)/13 < f-1 := by
  linarith

theorem one_core_linear {f : ℝ} (hf : 3 ≤ f) : 1+3*(f+1)/13 ≤ f-1 := by
  linarith

theorem eight_core_linear {f : ℝ} (hf : 12 ≤ f) : 8+3*(f+1)/13 ≤ f-1 := by
  linarith

/-- Capacity comparisons in units r²/2. This treats strictness at f=12 correctly. -/
theorem large_f_capacity_normalized {f jcore joutside : ℝ}
    (hf : 2 ≤ f) (hout : joutside < 3*(f+1)/13)
    (hcases : jcore = 0 ∨
      (f = 2 ∧ jcore < 1 ∧ joutside = 0) ∨
      (3 ≤ f ∧ jcore < 1) ∨
      (12 ≤ f ∧ jcore ≤ 8)) : jcore+joutside < f-1 := by
  rcases hcases with h | ⟨he,hc,ho⟩ | ⟨hf3,hc⟩ | ⟨hf12,hc⟩
  · rw [h,zero_add]
    exact hout.trans (no_core_linear hf)
  · linarith
  · have := one_core_linear hf3
    linarith
  · have := eight_core_linear hf12
    linarith

#print axioms crossBound_identity
#print axioms cross_one_impossible
#print axioms weight_lower_bound
#print axioms core_count_le_eight
#print axioms orientation_amount_strict
#print axioms large_f_capacity_normalized
end
end DotLean003.Allocation
