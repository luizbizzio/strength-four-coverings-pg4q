import DotLean001.InvertibleIncidence
open Finset Matrix
open scoped BigOperators
namespace DotLean001
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    (hinv : Ni*N=1) (hinter : N*D=A*N)
    (hA : ∀ x, -13*normSq x≤quad A x ∧ quad A x≤13*normSq x)
    (v : ι→ℝ) (hv : v≠0) (r : ℝ)
    (he : D.mulVec v=r • v) : -13≤r ∧ r≤13 := by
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

theorem actual_block_eigenvalue_bounds (B : Family 120) (h : IsCovering B)
    (v : Fin 120→ℝ) (hv : v≠0) (r : ℝ)
    (he : (blockDeviationMatrix B).mulVec v=r • v) : -13≤r ∧ r≤13 := by
  have hu := incidence_det_unit B h
  exact transported_eigenvalue_bound (incidenceMatrix B) (pointExcessMatrix B)
    (blockDeviationMatrix B) (incidenceMatrix B)⁻¹ (Matrix.nonsing_inv_mul _ hu)
    (actual_intertwine B h (by omega)) (point_excess_quadratic_actual B h (by omega)) v hv r he

theorem blockDeviation_hermitian (B : Family 120) : (blockDeviationMatrix B).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [Matrix.conjTranspose_apply,star_trivial,block_deviation_symmetric B j i]

theorem actual_all_block_eigenvalues_bounded (B : Family 120) (h : IsCovering B) :
    ∀ j, -13≤(blockDeviation_hermitian B).eigenvalues j ∧ (blockDeviation_hermitian B).eigenvalues j≤13 := by
  intro j
  let v := (WithLp.equiv 2 (Fin 120→ℝ)) ((blockDeviation_hermitian B).eigenvectorBasis j)
  have hv : v≠0 := by
    intro he
    have h1 : (blockDeviation_hermitian B).eigenvectorBasis j = 0 := (WithLp.equiv 2 (Fin 120→ℝ)).injective (by simpa [v] using he)
    exact ((blockDeviation_hermitian B).eigenvectorBasis.toBasis.ne_zero j) h1
  exact actual_block_eigenvalue_bounds B h v hv _ ((blockDeviation_hermitian B).mulVec_eigenvectorBasis j)

#print axioms actual_block_eigenvalue_bounds
#print axioms actual_all_block_eigenvalues_bounded
end DotLean001
