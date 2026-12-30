import Mathlib

/-! Arithmetic certificates for the strength-four manuscript, Sections 4–8.
The compression inequality is derived from the first-column norm and the PSD
determinant inequalities, without assuming that deviations are nonnegative,
or that a maximal off-diagonal entry is attained. -/

namespace DotLean003
namespace Compression
open Real
set_option maxHeartbeats 2000000

private theorem le_of_nonneg_sq_le {x y : ℝ} (hy : 0 ≤ y)
    (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hh
  have hh' := mul_pos (sub_pos.mpr hh) (show 0 < x+y by linarith)
  nlinarith only [hh', h]

/-- A calculus-free proof of manuscript Lemma 7.3.
The premises are exactly the relevant consequences of the spectral bound
on the compressed matrix. The sign of the off-diagonal entry is unrestricted. -/
theorem compression_bound {r n m a aStar b c : ℝ}
    (hr : 0 < r) (hm : 0 < m) (hn : m < n)
    (ha : a ≤ aStar) (hlo : -r ≤ a)
    (ht : aStar < r*(n-m)/(n+m))
    (hcol : a^2+b^2 ≤ r^2)
    (hdet : b^2 ≤ (r-a)*(r-c)) :
    n*a/2 + Real.sqrt (n*m)*b + m*c/2 ≤
    (n-m)*aStar/2 + Real.sqrt (n*m*(r^2-aStar^2)) := by
  have hn0 : 0 < n := lt_trans hm hn
  have hnm : 0 < n + m := add_pos hn0 hm
  have ht' : aStar*(n+m) < r*(n-m) := (lt_div_iff₀ hnm).mp ht
  have hstarR : aStar < r := by
    by_contra! hh
    have hp := mul_le_mul_of_nonneg_right hh hnm.le
    have hmr := mul_pos hm hr
    nlinarith only [hp, ht', hmr]
  have hRa : 0 < r-a := sub_pos.mpr (lt_of_le_of_lt ha hstarR)
  have hns : m*(r+a) ≤ n*(r-a) := by
    have hp := mul_le_mul_of_nonneg_right ha hnm.le
    nlinarith only [hp,ht']
  let x := Real.sqrt (r^2-a^2)
  let y := Real.sqrt (n*m)
  have hrad : 0 ≤ r^2-a^2 := by nlinarith only [hcol, sq_nonneg b]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = r^2-a^2 := Real.sq_sqrt hrad
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2 = n*m := Real.sq_sqrt (mul_nonneg hn0.le hm.le)
  have hb : b ≤ x := le_of_nonneg_sq_le hx0 (by nlinarith only [hcol,hx2])
  have hv : m*x ≤ y*(r-a) := by
    apply le_of_nonneg_sq_le (mul_nonneg hy0 hRa.le)
    have hdiff : (y*(r-a))^2-(m*x)^2 =
        (m*(r-a))*(n*(r-a)-m*(r+a)) := by
      calc
        _ = y^2*(r-a)^2-m^2*x^2 := by ring
        _ = _ := by rw [hy2,hx2]; ring
    have hp := mul_nonneg (mul_nonneg hm.le hRa.le) (sub_nonneg.mpr hns)
    nlinarith only [hdiff,hp]
  have hvertex : 0 ≤ 2*y*(r-a)-m*(x+b) := by
    have hmb := mul_le_mul_of_nonneg_left hb hm.le
    nlinarith only [hv,hmb]
  have hprod := mul_nonneg (sub_nonneg.mpr hb) hvertex
  have hdet' := mul_le_mul_of_nonneg_right hdet hm.le
  have hx2' : m*x^2 = m*(r^2-a^2) := congrArg (fun t : ℝ => m*t) hx2
  have hfirst : n*a/2+y*b+m*c/2 ≤ (n-m)*a/2+y*x := by
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad (show 0 < 2*(r-a) by positivity)
    nlinarith only [hprod,hdet',hx2',hbad']
  -- Tangent majorant for the circle x²+a²=r² at aStar.
  let z := Real.sqrt (r^2-aStar^2)
  have hstarlo : -r ≤ aStar := le_trans hlo ha
  by_cases he : aStar = -r
  · have hae : a=aStar := le_antisymm ha (by rw [he]; exact hlo)
    calc
      _ ≤ (n-m)*a/2+y*x := hfirst
      _ = (n-m)*aStar/2+y*z := by simp only [x,z,hae]
      _ = _ := by dsimp [y,z]; rw [Real.sqrt_mul (mul_nonneg hn0.le hm.le)]
  have hzrad : 0 < r^2-aStar^2 := by
    have hstrict : -r < aStar := lt_of_le_of_ne hstarlo (Ne.symm he)
    have hp := mul_pos (sub_pos.mpr hstarR)
          (show 0 < r+aStar by linarith only [hstrict])
    nlinarith only [hp]
  have hzpos : 0 < z := Real.sqrt_pos.2 hzrad
  have hz2 : z^2 = r^2-aStar^2 := Real.sq_sqrt hzrad.le
  have hdot : aStar*a+z*x ≤ r^2 := by
    nlinarith only [sq_nonneg (a-aStar),sq_nonneg (x-z),hx2,hz2]
  have hcoef : 2*y*aStar ≤ (n-m)*z := by
    by_cases hneg : aStar ≤ 0
    · have hp := mul_nonpos_of_nonneg_of_nonpos hy0 hneg
      have hpos := mul_nonneg (sub_nonneg.mpr hn.le) hzpos.le
      linarith only [hp,hpos]
    · have hpos : 0 ≤ (n-m)*z := mul_nonneg (sub_nonneg.mpr hn.le) hzpos.le
      apply le_of_nonneg_sq_le hpos
      have hsmall : 0 ≤ aStar*(n+m) :=
        mul_nonneg (le_of_lt (lt_of_not_ge hneg)) hnm.le
      have hbig : 0 < r*(n-m) := mul_pos hr (sub_pos.mpr hn)
      have hp := mul_nonneg (sub_nonneg.mpr ht'.le)
        (add_nonneg hbig.le hsmall)
      have heq : ((n-m)*z)^2-(2*y*aStar)^2 =
          (r*(n-m))^2-(aStar*(n+m))^2 := by
        calc
          _ = (n-m)^2*z^2-4*aStar^2*y^2 := by ring
          _ = _ := by rw [hz2,hy2]; ring
      nlinarith only [heq,hp]
  have htan : z*(x-z) ≤ aStar*(aStar-a) := by
    nlinarith only [hdot,hz2]
  have hmond : (n-m)*a/2+y*x ≤ (n-m)*aStar/2+y*z := by
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad hzpos
    have h1 := mul_le_mul_of_nonneg_left htan hy0
    have h2 := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr ha)
    nlinarith only [h1,h2,hbad']
  calc
    _ ≤ (n-m)*a/2+y*x := hfirst
    _ ≤ (n-m)*aStar/2+y*z := hmond
    _ = _ := by dsimp [x,y,z]; rw [Real.sqrt_mul (mul_nonneg hn0.le hm.le)]


/-- Evaluate a PSD test vector to derive the determinant inequality.
This is useful when the upstream spectral theorem is phrased as a quadratic
form bound rather than determinant positivity. -/
theorem determinant_of_psd {r a b c : ℝ} (ha : a < r)
    (hpsd : ∀ x y : ℝ, 0 ≤ (r-a)*x^2-2*b*x*y+(r-c)*y^2) :
    b^2 ≤ (r-a)*(r-c) := by
  have hp := hpsd b (r-a)
  by_contra! h
  have hp' := mul_pos (sub_pos.mpr ha) (sub_pos.mpr h)
  nlinarith only [hp,hp']

theorem neg_radius_le_of_column {r a b : ℝ} (hr : 0 ≤ r)
    (hcol : a^2+b^2 ≤ r^2) : -r ≤ a := by
  have h := le_of_nonneg_sq_le (x := -a) hr
    (by nlinarith only [hcol,sq_nonneg b])
  linarith only [h]

private theorem sqrt_lt_of_positive_gap {s t : ℝ} (ht : 0 < t)
    (h : s < t^2) : Real.sqrt s < t := by
  by_cases hs : 0 ≤ s
  · have hx := Real.sq_sqrt hs
    by_contra! hn
    have hprod := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ Real.sqrt s+t by positivity)
    nlinarith only [hprod,hx,h]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hs)]
    exact ht

theorem radical_lt {r n m aStar b0 : ℝ}
    (hpos : 0 < b0-(n-m)*aStar/2)
    (hgap : n*m*(r^2-aStar^2) < (b0-(n-m)*aStar/2)^2) :
    (n-m)*aStar/2+Real.sqrt (n*m*(r^2-aStar^2)) < b0 := by
  have h := sqrt_lt_of_positive_gap hpos hgap
  linarith only [h]

/-- Algebraic branch wrapper: the incurred charge is at most jmax and the
strict spectral/radical certificate is below b0. -/
theorem finite_branch {r n m a aStar b c d j b0 jmax A : ℝ}
    (hr : 0 < r) (hm : 0 < m) (hn : m < n)
    (ha : a ≤ aStar)
    (ht : aStar < r*(n-m)/(n+m))
    (hcol : a^2+b^2 ≤ r^2) (hdet : b^2 ≤ (r-a)*(r-c))
    (hd : d = n*a/2+Real.sqrt (n*m)*b+m*c/2)
    (hj : j ≤ jmax)
    (hpos : 0 < b0-(n-m)*aStar/2)
    (hgap : n*m*(r^2-aStar^2) < (b0-(n-m)*aStar/2)^2)
    (hcap : b0+jmax ≤ A) : d+j < A := by
  have hlo := neg_radius_le_of_column hr.le hcol
  have hcmp := compression_bound hr hm hn ha hlo ht hcol hdet
  have hrad := radical_lt hpos hgap
  linarith only [hd,hj,hcmp,hrad,hcap]

/-- Table 5: retained-label bound, including the corrected 161/2 entry.
The inputs respectively bound d(I), the negative removed-row sum, and d(W). -/
theorem retained_q4h1 {dI rows dW dU : ℝ}
    (hI : dI ≤ 15) (hrows : rows ≤ 32) (hW : dW ≤ 0)
    (hU : dU=dI+rows+dW) : dU ≤ 47 := by linarith
theorem retained_q4h2 {dI rows dW dU : ℝ}
    (hI : dI ≤ 7) (hrows : rows ≤ 32) (hW : dW ≤ 21)
    (hU : dU=dI+rows+dW) : dU ≤ 60 := by linarith
theorem retained_q4h3 {dI rows dW dU : ℝ}
    (hI : dI ≤ 1) (hrows : rows ≤ 48) (hW : dW ≤ 63/2)
    (hU : dU=dI+rows+dW) : dU ≤ 161/2 := by linarith
theorem retained_q5h1 {dI rows dW dU : ℝ}
    (hI : dI ≤ 18) (hrows : rows ≤ 50) (hW : dW ≤ 0)
    (hU : dU=dI+rows+dW) : dU ≤ 68 := by linarith
theorem retained_q5h2 {dI rows dW dU : ℝ}
    (hI : dI ≤ 2) (hrows : rows ≤ 50) (hW : dW ≤ 31)
    (hU : dU=dI+rows+dW) : dU ≤ 83 := by linarith

theorem capacity_q4h1 {a b c d j : ℝ}
    (ha : a ≤ 47/10) (hc : a^2+b^2 ≤ 21^2)
    (hdet : b^2 ≤ (21-a)*(21-c))
    (hd : d=20*a/2+Real.sqrt 40*b+2*c/2)
    (hj : j ≤ 45/2) : d+j < 231 := by
  exact finite_branch (r:=21) (n:=20) (m:=2) (aStar:=47/10)
    (b0:=172) (jmax:=45/2) (A:=231)
    (by norm_num) (by norm_num) (by norm_num) ha (by norm_num) hc hdet
    (by simpa only [show (20:ℝ)*2=40 by norm_num] using hd) hj
    (by norm_num) (by norm_num) (by norm_num)

theorem capacity_q4h2 {a b c d j : ℝ}
    (ha : a ≤ 120/19) (hc : a^2+b^2 ≤ 21^2)
    (hdet : b^2 ≤ (21-a)*(21-c))
    (hd : d=19*a/2+Real.sqrt 57*b+3*c/2)
    (hj : j ≤ 21/2) : d+j < 231 := by
  exact finite_branch (r:=21) (n:=19) (m:=3) (aStar:=120/19)
    (b0:=202) (jmax:=21/2) (A:=231)
    (by norm_num) (by norm_num) (by norm_num) ha (by norm_num) hc hdet
    (by simpa only [show (19:ℝ)*3=57 by norm_num] using hd) hj (by norm_num) (by norm_num) (by norm_num)

theorem capacity_q4h3 {a b c d j : ℝ}
    (ha : a ≤ 161/18) (hc : a^2+b^2 ≤ 21^2)
    (hdet : b^2 ≤ (21-a)*(21-c))
    (hd : d=18*a/2+Real.sqrt 72*b+4*c/2)
    (hj : j ≤ 3/2) : d+j < 231 := by
  exact finite_branch (r:=21) (n:=18) (m:=4) (aStar:=161/18)
    (b0:=224) (jmax:=3/2) (A:=231)
    (by norm_num) (by norm_num) (by norm_num) ha (by norm_num) hc hdet
    (by simpa only [show (18:ℝ)*4=72 by norm_num] using hd) hj (by norm_num) (by norm_num) (by norm_num)

theorem capacity_q5h1 {a b c d j : ℝ}
    (ha : a ≤ 68/15) (hc : a^2+b^2 ≤ 31^2)
    (hdet : b^2 ≤ (31-a)*(31-c))
    (hd : d=30*a/2+Real.sqrt 60*b+2*c/2)
    (hj : j ≤ 36) : d+j < 496 := by
  exact finite_branch (r:=31) (n:=30) (m:=2) (aStar:=68/15)
    (b0:=302) (jmax:=36) (A:=496)
    (by norm_num) (by norm_num) (by norm_num) ha (by norm_num) hc hdet
    (by simpa only [show (30:ℝ)*2=60 by norm_num] using hd) hj (by norm_num) (by norm_num) (by norm_num)

theorem capacity_q5h2 {a b c d j : ℝ}
    (ha : a ≤ 166/29) (hc : a^2+b^2 ≤ 31^2)
    (hdet : b^2 ≤ (31-a)*(31-c))
    (hd : d=29*a/2+Real.sqrt 87*b+3*c/2)
    (hj : j ≤ 4) : d+j < 496 := by
  exact finite_branch (r:=31) (n:=29) (m:=3) (aStar:=166/29)
    (b0:=359) (jmax:=4) (A:=496)
    (by norm_num) (by norm_num) (by norm_num) ha (by norm_num) hc hdet
    (by simpa only [show (29:ℝ)*3=87 by norm_num] using hd) hj (by norm_num) (by norm_num) (by norm_num)

/-- The witness confinement margin at every integer order q≥4.
In particular its q=4 value is one, not zero. -/
theorem witness_confinement {q : ℝ} (hq : 4 ≤ q) :
    2*(q+1)+3 < q^2+q+1-7 := by
  have hp := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+3 by linarith)
  nlinarith only [hp]

/-- Large order strict capacity from the simple compressed upper bound. -/
theorem capacity_large_order {q d j : ℝ} (hq : 6 ≤ q)
    (hd : d ≤ q^2+3*(q+1)+(q^2+q+1)*Real.sqrt (2*(q^2+q+1)))
    (hj : j ≤ 3*(q+1)*(q-1)/2) :
    d+j < (q^2+q+1)*(q^2+q+2)/2 := by
  let r := q^2+q+1
  have hq2 : 36 ≤ q^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+6 by linarith)
    nlinarith only [hp]
  have hr : 43 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  have hqbound : q^2+3*(q+1) < 2*r := by
    have hp := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+5 by linarith)
    dsimp [r]; nlinarith only [hp]
  have hcharge : 3*(q+1)*(q-1)/2 < 3*r/2 := by
    dsimp [r]; nlinarith only [hq]
  have hpoly : 0 < r^2-20*r+36 := by
    have hp := mul_pos (show 0 < r-2 by linarith) (show 0 < r-18 by linarith)
    nlinarith only [hp]
  have hroot : Real.sqrt (2*r) < (r-6)/2 := by
    apply sqrt_lt_of_positive_gap (by linarith : 0 < (r-6)/2)
    have hp : 0 < (r^2-20*r+36)/4 := div_pos hpoly (by norm_num)
    have he : ((r-6)/2)^2=2*r+(r^2-20*r+36)/4 := by ring
    rw [he]
    exact lt_add_of_pos_right _ hp
  have hmul := mul_lt_mul_of_pos_left hroot hr0
  change d ≤ q^2+3*(q+1)+r*Real.sqrt (2*r) at hd
  have hgoal : d+j < r*(r+1)/2 := by
    calc
      _ < (2*r+r*Real.sqrt (2*r))+3*r/2 :=
        add_lt_add (hd.trans_lt (add_lt_add_right hqbound _)) (hj.trans_lt hcharge)
      _ = 2*r+3*r/2+r*Real.sqrt (2*r) := by ring
      _ < 2*r+3*r/2+r*((r-6)/2) := by exact add_lt_add_left hmul _
      _ = _ := by ring
  convert hgoal using 1 <;> dsimp [r] <;> ring

/-- For q≥6 the compression threshold holds for the retained upper bound. -/
theorem large_order_threshold {q : ℝ} (hq : 6 ≤ q) :
    2*(q^2+3*(q+1))/(q^2+q) < 4 ∧
    4 < (q^2+q+1)*(q^2+q-2)/(q^2+q+2) := by
  have hq2 : 36 ≤ q^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+6 by linarith)
    nlinarith only [hp]
  constructor
  · apply (div_lt_iff₀ (show 0 < q^2+q by linarith)).2
    have hp := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+5 by linarith)
    nlinarith only [hq,hp]
  · apply (lt_div_iff₀ (show 0 < q^2+q+2 by linarith)).2
    have hA : 42 ≤ q^2+q := by linarith
    have hp := mul_nonneg (show 0 ≤ q^2+q-42 by linarith)
      (show 0 ≤ q^2+q+37 by linarith)
    nlinarith only [hp,hA]

/-- Larger-order branch with the actual compressed parameters. -/
theorem large_order_compressed_capacity {q a b c d j : ℝ} (hq : 6 ≤ q)
    (ha : a ≤ 2*(q^2+3*(q+1))/(q^2+q))
    (hc : a^2+b^2 ≤ (q^2+q+1)^2)
    (hdet : b^2 ≤ ((q^2+q+1)-a)*((q^2+q+1)-c))
    (hd : d=(q^2+q)*a/2+Real.sqrt ((q^2+q)*2)*b+2*c/2)
    (hj : j ≤ 3*(q+1)*(q-1)/2) :
    d+j < (q^2+q+1)*(q^2+q+2)/2 := by
  let r := q^2+q+1
  let n := q^2+q
  let aStar := 2*(q^2+3*(q+1))/n
  have hq2 : 36 ≤ q^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+6 by linarith)
    nlinarith only [hp]
  have hn : 2 < n := by dsimp [n]; linarith
  have hn0 : 0 ≤ n := by linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hthreshold : aStar < r*(n-2)/(n+2) :=
    lt_trans (large_order_threshold hq).1 (large_order_threshold hq).2
  have hcmp := compression_bound (r:=r) (n:=n) (m:=2) (aStar:=aStar)
    hr (by norm_num) hn ha (neg_radius_le_of_column hr.le hc) hthreshold hc hdet
  have hA0 : 0 ≤ aStar := by
    dsimp [aStar,n]
    exact div_nonneg (by nlinarith only [hq,hq2]) (by linarith)
  have haeq : n*aStar/2 = q^2+3*(q+1) := by
    dsimp [aStar]
    field_simp [show n ≠ 0 by linarith]
    <;> ring
  have hfirst : (n-2)*aStar/2 ≤ q^2+3*(q+1) := by
    nlinarith only [hA0,haeq]
  have hrad : Real.sqrt (n*2*(r^2-aStar^2)) ≤ r*Real.sqrt (2*r) := by
    have hr2 : 0 ≤ 2*r := by positivity
    have hsq : 0 ≤ r^2-aStar^2 := by
      have h := large_order_threshold hq
      have hrLarge : 43 ≤ r := by dsimp [r]; linarith
      have hstarLt : aStar < r := lt_trans h.1 (by linarith)
      have hp := mul_nonneg (sub_nonneg.mpr hstarLt.le) (add_nonneg hr.le hA0)
      nlinarith only [hp]
    have hp := mul_le_mul_of_nonneg_left (sub_le_self (r^2) (sq_nonneg aStar))
      (mul_nonneg hn0 (by norm_num : 0 ≤ (2:ℝ)))
    have hnr : n ≤ r := by dsimp [r,n]; linarith
    have hp' := mul_le_mul_of_nonneg_right hnr (show 0 ≤ 2*r^2 by positivity)
    have hroot2 := Real.sq_sqrt hr2
    have hroot := Real.sq_sqrt (mul_nonneg (mul_nonneg hn0 (by norm_num : 0 ≤ (2:ℝ))) hsq)
    apply le_of_nonneg_sq_le (mul_nonneg hr.le (Real.sqrt_nonneg _))
    calc
      _ = n*2*(r^2-aStar^2) := hroot
      _ ≤ n*2*r^2 := hp
      _ ≤ r*2*r^2 := by nlinarith only [hp']
      _ = _ := by calc
        _ = r^2*(2*r) := by ring
        _ = r^2*(Real.sqrt (2*r))^2 := by rw [hroot2]
        _ = _ := by ring
  have hd' : d ≤ q^2+3*(q+1)+r*Real.sqrt (2*r) := by
    change d=n*a/2+Real.sqrt (n*2)*b+2*c/2 at hd
    linarith only [hcmp,hd,hfirst,hrad]
  exact capacity_large_order hq hd' hj

/-- No, one, or several cores: the exact scalar comparisons for f≥2.
These are expressed in units r²/2. -/
theorem capacity_no_core {f : ℝ} (hf : 2 ≤ f) :
    3*(f+1)/13 < f-1 := by linarith
theorem capacity_one_core {f : ℝ} (hf : 3 ≤ f) :
    1+3*(f+1)/13 ≤ f-1 := by linarith
theorem capacity_many_cores {f : ℝ} (hf : 12 ≤ f) :
    8+3*(f+1)/13 ≤ f-1 := by linarith

/-- Unit excess, containing core, P≥2. -/
theorem capacity_unit_core {q : ℝ} (hq : 4 ≤ q) :
    2*(q^2+q+1)+(q-1)*q^2+
      (q*(q+1)/2-2)*(q^2+q+1)/2 <
      (q^2+q+1)*(q^2+q+2)/2 := by
  have hM : 2*(q-1) < q*(q+1)/2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+1 by linarith)
    nlinarith only [hp]
  have hr : 0 < q^2+q+1 := by nlinarith only [sq_nonneg q,hq]
  have hp := mul_pos (sub_pos.mpr hM) hr
  have hp' := mul_pos (show 0 < q-1 by linarith)
    (show 0 < q+1 by linarith)
  nlinarith only [hp,hp']

/-- Exact scalar contradiction when every tight pair must belong to a core. -/
theorem final_count_arithmetic {q : ℝ} (hq : 4 ≤ q) :
    (q*(q^2+q+1)*q+q-1) > (q*(q+1)/2)*(q^2+q+1) := by
  have hp := mul_pos (show 0 < q by linarith) (show 0 < q-1 by linarith)
  have hr : 0 < q^2+q+1 := by nlinarith only [sq_nonneg q,hq]
  have h := mul_pos (show 0 < q^2-q*(q+1)/2 by nlinarith only [hp]) hr
  nlinarith only [h,hq]

#print axioms compression_bound
#print axioms capacity_q4h3
#print axioms large_order_compressed_capacity
#print axioms final_count_arithmetic

end Compression
end DotLean003
