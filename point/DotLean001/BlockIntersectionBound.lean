import DotLean001.LinkSpectralBound
open Finset Matrix
open scoped BigOperators
namespace DotLean001
theorem actual_block_deviation_entries (B : Family 120) (h : IsCovering B)
    (i j : Fin 120) (hij : i≠j) : -13≤blockDeviationMatrix B i j ∧ blockDeviationMatrix B i j≤13 := by
  let T : Finset (Fin 120) := {i,j}
  have hc : T.card=2 := by simp [T,hij]
  have hp := actual_block_quadratic_bound B h (indicatorReal T)
  rw [normSq_indicator,quad_indicator,hc] at hp
  have hd (i : Fin 120) : blockDeviationMatrix B i i=0 := by simp [blockDeviationMatrix]
  have hh : (∑ a∈T,∑ b∈T,blockDeviationMatrix B a b)=2*blockDeviationMatrix B i j := by
    simp [T,hij,Ne.symm hij,hd,block_deviation_symmetric B j i]
    ring
  rw [hh] at hp
  norm_num only [Nat.cast_ofNat] at hp
  constructor <;> linarith [hp.1,hp.2]
theorem actual_block_intersection_le_26 (B : Family 120) (h : IsCovering B)
    (i j : Fin 120) (hij : i≠j) : (B i∩B j).card≤26 := by
  have hp := (actual_block_deviation_entries B h i j hij).2
  simp [blockDeviationMatrix,hij] at hp
  have hh : ((B i∩B j).card:ℝ)≤26 := by linarith
  exact_mod_cast hh
#print axioms actual_block_intersection_le_26
end DotLean001
