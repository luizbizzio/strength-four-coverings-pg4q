import Mathlib
open Finset Matrix
open scoped BigOperators
namespace DotLean003
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def onesMatrix (α : Type*) (β : Type*) : Matrix α β ℝ := fun _ _ => 1

def quad (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
 ∑ i, ∑ j, A i j * x i * x j
def normSq (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

theorem row_col_quadratic_bound (A : ι → ι → ℝ) (x : ι → ℝ) (r : ℝ)
    (hn : ∀ i j,0≤A i j)
    (hr : ∀ i,∑ j,A i j=r)
    (hc : ∀ j,∑ i,A i j=r) :
    -r*normSq x ≤ quad A x ∧ quad A x ≤ r*normSq x := by
  have hleft : (∑ i,∑ j,A i j * x i^2) = r*normSq x := by
    unfold normSq
    simp_rw [← sum_mul,hr,mul_sum]
  have hright : (∑ i,∑ j,A i j * x j^2) = r*normSq x := by
    rw [sum_comm]
    unfold normSq
    simp_rw [← sum_mul,hc,mul_sum]
  have hup : ∀ i j, 2*(A i j*x i*x j) ≤ A i j*x i^2+A i j*x j^2 := by
    intro i j
    have hh : 0≤A i j*(x i-x j)^2 := mul_nonneg (hn i j) (sq_nonneg _)
    nlinarith only [hh]
  have hlo : ∀ i j, -(A i j*x i^2+A i j*x j^2) ≤ 2*(A i j*x i*x j) := by
    intro i j
    have hh : 0≤A i j*(x i+x j)^2 := mul_nonneg (hn i j) (sq_nonneg _)
    nlinarith only [hh]
  have hu : (∑ i,∑ j, 2*(A i j*x i*x j)) ≤
      ∑ i,∑ j,(A i j*x i^2+A i j*x j^2) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => hup i j))
  have hl : (∑ i,∑ j,-(A i j*x i^2+A i j*x j^2)) ≤
      ∑ i,∑ j,2*(A i j*x i*x j) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => hlo i j))
  simp_rw [sum_add_distrib,←mul_sum,hleft,hright] at hu
  simp_rw [sum_neg_distrib,sum_add_distrib,←mul_sum,hleft,hright] at hl
  unfold quad
  constructor <;> linarith

theorem quad_add_matrix (A B : Matrix ι ι ℝ) (x : ι→ℝ) :
    quad (A+B) x = quad A x+quad B x := by
  unfold quad
  simp only [Matrix.add_apply,add_mul,sum_add_distrib]
theorem quad_smul_matrix (n : ℝ) (A : Matrix ι ι ℝ) (x : ι→ℝ) :
    quad (n • A) x = n*quad A x := by
  unfold quad
  simp [Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
theorem quad_eye (x : ι→ℝ) : quad (1 : Matrix ι ι ℝ) x=normSq x := by
  classical
  unfold quad normSq
  apply sum_congr rfl
  intro i hi
  simp [Matrix.one_apply,ite_mul,mul_ite,pow_two,eq_comm]
theorem quad_all_ones (x : ι→ℝ) : quad (onesMatrix ι ι) x=(∑ i,x i)^2 := by
  unfold quad onesMatrix
  simp only [one_mul]
  simp_rw [←mul_sum,←sum_mul]
  ring
theorem normSq_pos_of_ne_zero (x : ι→ℝ) (hx : x≠0) : 0<normSq x := by
  classical
  have h : ∃ i,x i≠0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i,hi⟩ := h
  unfold normSq
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
theorem quad_eq_dot (A : Matrix ι ι ℝ) (x : ι→ℝ) :
    dotProduct (star x) (A.mulVec x)=quad A x := by
  simp only [dotProduct,Matrix.mulVec,quad,Pi.star_apply,star_trivial,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring
theorem det_unit_of_gram_pos (N : Matrix ι ι ℝ) (hG : (N*N.transpose).PosDef) : IsUnit N.det := by
  have hp := hG.det_pos
  rw [Matrix.det_mul,Matrix.det_transpose] at hp
  apply isUnit_iff_ne_zero.mpr
  intro hz
  rw [hz,zero_mul] at hp
  exact (lt_irrefl (0:ℝ)) hp
theorem quad_of_eigenvector (A : Matrix ι ι ℝ) (x : ι→ℝ) (r : ℝ)
    (hx : A.mulVec x=r • x) :
    quad A x=r*normSq x := by
  rw [←quad_eq_dot,hx]
  simp only [dotProduct,Pi.star_apply,star_trivial,Pi.smul_apply,smul_eq_mul,normSq,mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

theorem mulVec_nonzero_of_inv (N Ni : Matrix ι ι ℝ) (h : Ni*N=1)
    (v : ι→ℝ) (hv : v≠0) : N.mulVec v≠0 := by
  intro he
  have hh := congrArg (fun A : Matrix ι ι ℝ => A.mulVec v) h
  change (Ni*N).mulVec v=(1 : Matrix ι ι ℝ).mulVec v at hh
  rw [←Matrix.mulVec_mulVec,he] at hh
  simp at hh
  exact hv hh.symm

theorem transported_eigenvector (N A D : Matrix ι ι ℝ)
    (h : N*D=A*N) (v : ι→ℝ) (r : ℝ)
    (hv : D.mulVec v=r • v) :
    A.mulVec (N.mulVec v)=r • N.mulVec v := by
  rw [Matrix.mulVec_mulVec,←h,←Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul]

theorem transported_eigenvalue_bound (N A D Ni : Matrix ι ι ℝ)
    (hinv : Ni*N=1) (hinter : N*D=A*N) (R : ℝ)
    (hA : ∀ x, -R*normSq x≤quad A x ∧ quad A x≤R*normSq x)
    (v : ι→ℝ) (hv : v≠0) (r : ℝ)
    (he : D.mulVec v=r • v) : -R≤r ∧ r≤R := by
  have hnv : N.mulVec v≠0 := mulVec_nonzero_of_inv N Ni hinv v hv
  have heig := transported_eigenvector N A D hinter v r he
  have hq := quad_of_eigenvector _ _ _ heig
  have hb := hA (N.mulVec v)
  rw [hq] at hb
  have hn := normSq_pos_of_ne_zero _ hnv
  constructor
  · by_contra! hn1
    have hm := mul_lt_mul_of_pos_right hn1 hn
    linarith [hb.1]
  · by_contra! hn1
    have hm := mul_lt_mul_of_pos_right hn1 hn
    linarith [hb.2]

theorem vecMul_eq_transpose_mulVec (U : Matrix ι ι ℝ) (x : ι→ℝ) :
    Matrix.vecMul x U=U.transpose.mulVec x := by
  funext i
  simp only [Matrix.vecMul,Matrix.mulVec,Matrix.transpose_apply,dotProduct]
  apply sum_congr rfl
  intro j hj
  ring
theorem quad_orthogonal_conjugation (U A : Matrix ι ι ℝ) (x : ι→ℝ) :
    quad (U*A*U.transpose) x=quad A (U.transpose.mulVec x) := by
  rw [←quad_eq_dot,←quad_eq_dot]
  have hstar (v : ι→ℝ) : star v=v := by funext i; simp
  simp only [hstar]
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_eq_transpose_mulVec]
theorem normSq_orthogonal (U : Matrix ι ι ℝ) (hU : U*U.transpose=1) (x : ι→ℝ) :
    normSq (U.transpose.mulVec x)=normSq x := by
  have hh := quad_orthogonal_conjugation U (1:Matrix ι ι ℝ) x
  rw [mul_one,hU,quad_eye,quad_eye] at hh
  exact hh.symm
theorem quad_diagonal (r x : ι→ℝ) :
    quad (Matrix.diagonal r) x=∑ i,r i*(x i)^2 := by
  unfold quad
  apply sum_congr rfl
  intro i hi
  simp [Matrix.diagonal_apply,ite_mul,mul_ite,pow_two,mul_assoc]
theorem quad_diagonal_bounds (r x : ι→ℝ) (R : ℝ) (h : ∀ i, -R≤r i ∧ r i≤R) :
    -R*normSq x≤quad (Matrix.diagonal r) x ∧ quad (Matrix.diagonal r) x≤R*normSq x := by
  rw [quad_diagonal]
  unfold normSq
  rw [mul_sum,mul_sum]
  exact ⟨sum_le_sum (fun i _=> mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _)),
    sum_le_sum (fun i _=> mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _))⟩
theorem orthogonal_quad_bound (U A : Matrix ι ι ℝ) (r x : ι→ℝ) (R : ℝ)
    (hU : U*U.transpose=1) (hA : A=U*(Matrix.diagonal r)*U.transpose)
    (h : ∀ i,-R≤r i ∧ r i≤R) : -R*normSq x≤quad A x ∧ quad A x≤R*normSq x := by
  rw [hA,quad_orthogonal_conjugation]
  have hh := quad_diagonal_bounds r (U.transpose.mulVec x) R h
  rwa [normSq_orthogonal U hU x] at hh
def indicatorReal (T : Finset ι) : ι→ℝ := fun i => if i∈T then 1 else 0
theorem normSq_indicator (T : Finset ι) : normSq (indicatorReal T)=(T.card:ℝ) := by
  unfold normSq indicatorReal
  have he (i : ι) : (if i∈T then (1:ℝ) else 0)^2=if i∈T then 1 else 0 := by split <;> norm_num
  simp_rw [he,←sum_filter]
  simp
theorem quad_indicator (A : Matrix ι ι ℝ) (T : Finset ι) :
    quad A (indicatorReal T)=∑ i∈T,∑ j∈T,A i j := by
  unfold quad indicatorReal
  have hterm (i j : ι) :
      A i j * (if i∈T then (1:ℝ) else 0) * (if j∈T then (1:ℝ) else 0) =
      if i∈T then (if j∈T then A i j else 0) else 0 := by
    by_cases hi : i∈T <;> by_cases hj : j∈T <;> simp [hi,hj]
  simp_rw [hterm]
  have hs (i : ι) : (∑ j : ι,if i∈T then (if j∈T then A i j else 0) else 0) =
       if i∈T then ∑ j∈T,A i j else 0 := by
    by_cases hi : i∈T
    · simp [hi,←sum_filter]
    · simp [hi]
  simp_rw [hs,←sum_filter]
  simp


/-- Actual positive definiteness for the square incidence Gram matrix.
The point excess is entrywise nonnegative with constant row sum R and symmetric.
The leading diagonal coefficient a strictly exceeds R. -/
theorem gram_posdef_of_excess (N Phi : Matrix ι ι ℝ) (a R : ℝ)
    (hG : N*N.transpose = a • (1 : Matrix ι ι ℝ) + R • onesMatrix ι ι + Phi)
    (hna : 0 ≤ R) (ha : R < a)
    (hn : ∀ i j,0≤Phi i j)
    (hr : ∀ i, ∑ j, Phi i j = R)
    (hs : ∀ i j, Phi i j = Phi j i) :
    (N*N.transpose).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
    apply sum_congr rfl
    intro k hk
    ring
  · intro x hx
    rw [quad_eq_dot, hG, quad_add_matrix, quad_add_matrix, quad_smul_matrix,
      quad_smul_matrix, quad_eye, quad_all_ones]
    have hc : ∀ j, ∑ i, Phi i j = R := by
      intro j
      simp_rw [hs _ j]
      exact hr j
    have hb := (row_col_quadratic_bound Phi x R hn hr hc).1
    have h1 := normSq_pos_of_ne_zero x hx
    have h2 := mul_pos (sub_pos.mpr ha) h1
    have h3 := mul_nonneg hna (sq_nonneg (∑ i, x i))
    linarith only [hb,h2,h3]

/-- Symmetric excess matrix bound transported along an actual invertible
intertwiner; no nonnegativity is required for the target matrix. -/
theorem spectral_quadratic_transfer (N Phi Delta : Matrix ι ι ℝ) (a R : ℝ)
    (hG : N*N.transpose = a • (1 : Matrix ι ι ℝ) + R • onesMatrix ι ι + Phi)
    (hna : 0 ≤ R) (ha : R < a)
    (hn : ∀ i j,0≤Phi i j)
    (hr : ∀ i, ∑ j, Phi i j = R)
    (hs : ∀ i j, Phi i j = Phi j i)
    (hinter : N*Delta=Phi*N)
    (hD : Delta.IsHermitian)
    (x : ι→ℝ) :
    -R*normSq x ≤ quad Delta x ∧ quad Delta x ≤ R*normSq x := by
  have hunit := det_unit_of_gram_pos N (gram_posdef_of_excess N Phi a R hG hna ha hn hr hs)
  have hc : ∀ j, ∑ i, Phi i j=R := by
    intro j
    simp_rw [hs _ j]
    exact hr j
  have hbound : ∀ y, -R*normSq y ≤ quad Phi y ∧ quad Phi y ≤ R*normSq y :=
    fun y => row_col_quadratic_bound Phi y R hn hr hc
  have heigen : ∀ j, -R ≤ hD.eigenvalues j ∧ hD.eigenvalues j ≤ R := by
    intro j
    let y := (WithLp.equiv 2 (ι→ℝ)) (hD.eigenvectorBasis j)
    have hy : y≠0 := by
      intro he
      have h1 : hD.eigenvectorBasis j = 0 :=
        (WithLp.equiv 2 (ι→ℝ)).injective (by simpa [y] using he)
      exact (hD.eigenvectorBasis.toBasis.ne_zero j) h1
    exact transported_eigenvalue_bound N Phi Delta N⁻¹ (Matrix.nonsing_inv_mul _ hunit)
      hinter R hbound y hy _ (hD.mulVec_eigenvectorBasis j)
  let U : Matrix ι ι ℝ := hD.eigenvectorUnitary
  have hU : U*U.transpose=1 := by
    have hu : U*star U=1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.property
    simpa [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hA : Delta = U*Matrix.diagonal hD.eigenvalues*U.transpose := by
    simpa [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using hD.spectral_theorem
  exact orthogonal_quad_bound U _ _ x R hU hA heigen

#print axioms spectral_quadratic_transfer
#print axioms gram_posdef_of_excess
end DotLean003
