import DotLean001.EigenBound
import DotLean001.OrthogonalQuad
open Finset Matrix
open scoped BigOperators
namespace DotLean001
theorem actual_block_quadratic_bound (B : Family 120) (h : IsCovering B) (x : Fin 120→ℝ) :
    -13*normSq x≤quad (blockDeviationMatrix B) x ∧ quad (blockDeviationMatrix B) x≤13*normSq x := by
  let hh := blockDeviation_hermitian B
  let U : Matrix (Fin 120) (Fin 120) ℝ := hh.eigenvectorUnitary
  have hU : U*U.transpose=1 := by
    -- Matrix eigenvector basis is orthonormal; use its unitary identity.
    have hu : U*star U=1 := Matrix.mem_unitaryGroup_iff.mp hh.eigenvectorUnitary.property
    simpa [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hA : blockDeviationMatrix B = U*Matrix.diagonal hh.eigenvalues*U.transpose := by
    simpa [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using hh.spectral_theorem
  exact orthogonal_quad_bound U _ _ x hU hA (actual_all_block_eigenvalues_bounded B h)
#print axioms actual_block_quadratic_bound
end DotLean001
