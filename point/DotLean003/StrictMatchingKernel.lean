import DotLean003.StrictMatchingBase
open Finset
open scoped BigOperators
namespace DotLean003.Strict
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
-- A rectangular real linear map with more columns than rows has a nonzero kernel vector.
theorem nonzero_kernel_of_more_columns (a : κ → ι → ℝ)
    (h : Fintype.card κ < Fintype.card ι) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ ∀ j : κ, ∑ i : ι, a j i * x i = 0 := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun x j => ∑ i : ι, a j i*x i
      map_add' := by intro x y; funext j; simp [mul_add,sum_add_distrib]
      map_smul' := by intro c x; funext j; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]; apply sum_congr rfl; intro i hi; change a j i * (c * x i) = c * (a j i * x i); ring }
  by_cases hn : ∃ x : ι → ℝ, x ≠ 0 ∧ ∀ j : κ, ∑ i : ι,a j i*x i=0
  · exact hn
  · exfalso
    have hinj : Function.Injective L := by
      apply (LinearMap.ker_eq_bot).mp
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact hn ⟨x,hx0,fun j => congrFun (LinearMap.mem_ker.mp hx) j⟩
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    have hle : Fintype.card ι ≤ Fintype.card κ := by simpa using hd
    omega
end DotLean003.Strict
