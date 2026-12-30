import DotLean003.CompressionIncidence

/-! Actual-covering wrappers for the five exceptional unit-excess branches.
The finite constants are exact arithmetic; the points, labels, and signed
deviation matrix are the actual hypothetical covering. -/

namespace DotLean003
namespace Compression
open Finset
set_option maxHeartbeats 2000000

theorem finite_unit_capacity {q : ℕ} (hq : 4 ≤ q)
    (B : Spectral.Family q) (hB : Spectral.Regular q B)
    (U V : Finset (Spectral.Pt q)) (hUV : Disjoint U V)
    (n m R D aStar j jmax b0 A : ℝ)
    (hN : (U.card:ℝ)=n) (hM : (V.card:ℝ)=m) (hR : (r q:ℝ)=R)
    (hm : 0 < m) (hn : m < n) (hd : Spectral.d B U≤D)
    (hD : 2*D=n*aStar) (hj : j≤jmax)
    (ht : aStar < R*(n-m)/(n+m))
    (hpos : 0 < b0-(n-m)*aStar/2)
    (hgap : n*m*(R^2-aStar^2) < (b0-(n-m)*aStar/2)^2)
    (hcap : b0+jmax≤A) :
    Spectral.d B (U∪V)+j < A := by
  have hn0 : 0 < n := lt_trans hm hn
  have hα : 2*Spectral.d B U/n≤aStar := by
    apply (div_le_iff₀ hn0).2
    linarith only [hd,hD]
  have h := covering_compression hq B hB U V hUV
    (by rwa [hM]) (by rwa [hM,hN]) aStar (by rwa [hN]) (by rwa [hN,hM,hR])
  rw [hN,hM,hR] at h
  have hh := radical_lt hpos hgap
  linarith only [h,hh,hj,hcap]

theorem covering_capacity_q4h1
    (B : Spectral.Family 4) (hB : Spectral.Regular 4 B)
    (U V : Finset (Spectral.Pt 4)) (hUV : Disjoint U V)
    (hN : U.card=20) (hM : V.card=2) (hd : Spectral.d B U≤47)
    (j : ℝ) (hj : j≤45/2) : Spectral.d B (U∪V)+j < 231 := by
  exact finite_unit_capacity (by omega) B hB U V hUV
    20 2 21 47 (47/10) j (45/2) 172 231
    (by simp [hN]) (by simp [hM]) (by norm_num [r])
    (by norm_num) (by norm_num) hd (by norm_num) hj (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem covering_capacity_q4h2
    (B : Spectral.Family 4) (hB : Spectral.Regular 4 B)
    (U V : Finset (Spectral.Pt 4)) (hUV : Disjoint U V)
    (hN : U.card=19) (hM : V.card=3) (hd : Spectral.d B U≤60)
    (j : ℝ) (hj : j≤21/2) : Spectral.d B (U∪V)+j < 231 := by
  exact finite_unit_capacity (by omega) B hB U V hUV
    19 3 21 60 (120/19) j (21/2) 202 231
    (by simp [hN]) (by simp [hM]) (by norm_num [r])
    (by norm_num) (by norm_num) hd (by norm_num) hj (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem covering_capacity_q4h3
    (B : Spectral.Family 4) (hB : Spectral.Regular 4 B)
    (U V : Finset (Spectral.Pt 4)) (hUV : Disjoint U V)
    (hN : U.card=18) (hM : V.card=4) (hd : Spectral.d B U≤161/2)
    (j : ℝ) (hj : j≤3/2) : Spectral.d B (U∪V)+j < 231 := by
  exact finite_unit_capacity (by omega) B hB U V hUV
    18 4 21 (161/2) (161/18) j (3/2) 224 231
    (by simp [hN]) (by simp [hM]) (by norm_num [r])
    (by norm_num) (by norm_num) hd (by norm_num) hj (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem covering_capacity_q5h1
    (B : Spectral.Family 5) (hB : Spectral.Regular 5 B)
    (U V : Finset (Spectral.Pt 5)) (hUV : Disjoint U V)
    (hN : U.card=30) (hM : V.card=2) (hd : Spectral.d B U≤68)
    (j : ℝ) (hj : j≤36) : Spectral.d B (U∪V)+j < 496 := by
  exact finite_unit_capacity (by omega) B hB U V hUV
    30 2 31 68 (68/15) j 36 302 496
    (by simp [hN]) (by simp [hM]) (by norm_num [r])
    (by norm_num) (by norm_num) hd (by norm_num) hj (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem covering_capacity_q5h2
    (B : Spectral.Family 5) (hB : Spectral.Regular 5 B)
    (U V : Finset (Spectral.Pt 5)) (hUV : Disjoint U V)
    (hN : U.card=29) (hM : V.card=3) (hd : Spectral.d B U≤83)
    (j : ℝ) (hj : j≤4) : Spectral.d B (U∪V)+j < 496 := by
  exact finite_unit_capacity (by omega) B hB U V hUV
    29 3 31 83 (166/29) j 4 359 496
    (by simp [hN]) (by simp [hM]) (by norm_num [r])
    (by norm_num) (by norm_num) hd (by norm_num) hj (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- For q≥6 a direct relaxed estimate of the same compression matrix is
already strict. It is useful to avoid radical arithmetic in this branch:
the omitted-row bound and the spectral quadratic control imply the
full recipient bound with +r additional slack. -/
theorem covering_capacity_q_ge6 {q : ℕ} (hq : 6 ≤ q)
    (B : Spectral.Family q) (hB : Spectral.Regular q B)
    (U V : Finset (Spectral.Pt q)) (hUV : Disjoint U V)
    (hN : U.card+1=r q) (hM : V.card=2)
    (hd : Spectral.d B U ≤ (q:ℝ)^2+3*((q:ℝ)+1))
    (j : ℝ) (hj : j≤3*((q:ℝ)+1)*((q:ℝ)-1)/2) :
    Spectral.d B (U∪V)+j < (r q:ℝ)*((r q:ℝ)+1)/2 := by
  let R : ℝ := r q
  let n : ℝ := U.card
  let m : ℝ := V.card
  let A := Spectral.Delta B
  let a := rectSum A U U/n
  let b := rectSum A U V/(Real.sqrt n*Real.sqrt m)
  let c := rectSum A V V/m
  have hqR : (6:ℝ)≤(q:ℝ) := by exact_mod_cast hq
  have hrEq : R=(q:ℝ)^2+(q:ℝ)+1 := by dsimp [R,r]; push_cast; ring
  have hq2 : 36 ≤ (q:ℝ)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hqR) (show 0 ≤ (q:ℝ)+6 by linarith)
    nlinarith only [hh]
  have hR : 43≤R := by linarith only [hrEq,hqR,hq2]
  have hR0 : 0 < R := by linarith
  have hnEq : n+1=R := by dsimp [n,R]; exact_mod_cast hN
  have hmEq : m=2 := by dsimp [m]; simp [hM]
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hA : ∀ i j,A i j=A j i := Spectral.block_deviation_symmetric B
  have hquad : ∀ z : Spectral.Pt q→ℝ,
      -R*normSq z≤quad A z ∧ quad A z≤R*normSq z :=
    fun z=>Spectral.actual_block_quadratic_bound (by omega : 4≤q) B hB z
  have hcquad : ∀ s t : ℝ,
      -R*(s^2+t^2)≤a*s^2+2*b*s*t+c*t^2 ∧
      a*s^2+2*b*s*t+c*t^2≤R*(s^2+t^2) := by
    intro s t
    have h := hquad (mix U V (s/Real.sqrt n) (t/Real.sqrt m))
    have he := normalized_mix_data A hA U V hUV hn0 hm0 s t
    change -R*normSq (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) ≤
      quad A (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) ∧
      quad A (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) ≤
      R*normSq (mix U V (s/Real.sqrt (U.card:ℝ)) (t/Real.sqrt (V.card:ℝ))) at h
    rw [he.1,he.2] at h
    exact h
  have hcond := matrix_conditions hR0.le hcquad
  have hb : b≤R := by
    by_contra! hb'
    have hh := mul_pos (sub_pos.mpr hb') (show 0 < b+R by linarith)
    nlinarith only [hh,hcond.2.2.1,sq_nonneg a]
  have hcR : c≤R := by
    have hh := (hcquad 0 1).2
    norm_num at hh
    exact hh
  have hdU : rectSum A U U/2=Spectral.d B U := rfl
  have haU : n*a=rectSum A U U := by
    dsimp [a]
    field_simp [ne_of_gt hn0] <;> ring
  have hcross : Real.sqrt (n*m)*b=rectSum A U V := by
    dsimp [b]
    rw [Real.sqrt_mul hn0.le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hn0),ne_of_gt (Real.sqrt_pos.2 hm0)] <;> ring
  have hVV : m*c=rectSum A V V := by dsimp [c]; field_simp [ne_of_gt hm0] <;> ring
  have hUVA : Spectral.d B (U∪V)=
      (rectSum A U U+2*rectSum A U V+rectSum A V V)/2 := by
    change rectSum A (U∪V) (U∪V)/2=_
    rw [rect_union A hA U V hUV]
  have hroot : Real.sqrt (n*m)≤Real.sqrt (2*R) := by
    apply Real.sqrt_le_sqrt
    rw [hmEq]
    linarith only [hnEq]
  have hcrossBound : rectSum A U V≤R*Real.sqrt (2*R) := by
    calc
      _ = Real.sqrt (n*m)*b := hcross.symm
      _ ≤ Real.sqrt (n*m)*R :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      _ ≤ R*Real.sqrt (2*R) := by
        rw [mul_comm (Real.sqrt (n*m)) R]
        exact mul_le_mul_of_nonneg_left hroot hR0.le
  have hVBound : rectSum A V V/2≤R := by
    rw [←hVV,hmEq]
    linarith only [hcR]
  have hD : (q:ℝ)^2+3*((q:ℝ)+1) < 2*R := by
    rw [hrEq]
    have hp := mul_nonneg (sub_nonneg.mpr hqR) (show 0≤(q:ℝ)+5 by linarith)
    nlinarith only [hp]
  have hJ : j < 3*R/2 := by
    rw [hrEq]
    nlinarith only [hj,hqR]
  have hPoly : 0 < R^2-24*R+64 := by
    have hh := mul_nonneg (show 0≤R-43 by linarith) (show 0≤R+19 by linarith)
    nlinarith only [hh]
  have hRoot2 : Real.sqrt (2*R) < (R-8)/2 := by
    have hs := Real.sq_sqrt (show 0≤2*R by positivity)
    by_contra! ht
    have hp := mul_nonneg (sub_nonneg.mpr ht)
      (show 0≤Real.sqrt (2*R)+(R-8)/2 by have := Real.sqrt_nonneg (2*R); linarith)
    nlinarith only [hp,hs,hPoly]
  have hRootMul := mul_lt_mul_of_pos_left hRoot2 hR0
  change _ < R*(R+1)/2
  nlinarith only [hUVA,hdU,hd,hcrossBound,hVBound,hD,hJ,hRootMul]

#print axioms finite_unit_capacity
#print axioms covering_capacity_q4h3
#print axioms covering_capacity_q_ge6
end Compression
end DotLean003
