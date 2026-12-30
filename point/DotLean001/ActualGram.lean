import DotLean001.IncidenceGram
open Finset Matrix
open scoped BigOperators
namespace DotLean001

def pointExcessMatrix (B : Family b) : Matrix Point Point ℝ :=
  fun x y => if x=y then 0 else ((through B ({x,y} : Finset Point)).card:ℝ)-13
def blockDeviationMatrix (B : Family b) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j => if i=j then 0 else ((B i∩B j).card:ℝ)-13
def onesMatrix (α : Type*) (β : Type*) : Matrix α β ℝ := fun _ _ => 1

theorem gram_point_identity (B : Family b) (h : IsCovering B) (hb : b≤120) :
    incidenceMatrix B*(incidenceMatrix B).transpose =
      27 • (1 : Matrix Point Point ℝ)+13 • onesMatrix Point Point+pointExcessMatrix B := by
  ext x y
  simp only [Matrix.add_apply,Matrix.smul_apply]
  by_cases he : x=y
  · subst y
    rw [gram_diagonal_regular B h hb x]
    norm_num [pointExcessMatrix,onesMatrix,Matrix.one_apply]
  · rw [point_gram_entry]
    simp [pointExcessMatrix,onesMatrix,Matrix.one_apply,he]

theorem gram_block_identity (B : Family b) (h : IsCovering B) :
    (incidenceMatrix B).transpose*incidenceMatrix B =
      27 • (1 : Matrix (Fin b) (Fin b) ℝ)+13 • onesMatrix (Fin b) (Fin b)+blockDeviationMatrix B := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply]
  by_cases he : i=j
  · subst j
    rw [gram_block_diagonal B h i]
    norm_num [blockDeviationMatrix,onesMatrix,Matrix.one_apply]
  · rw [block_gram_entry]
    simp [blockDeviationMatrix,onesMatrix,Matrix.one_apply,he]

theorem point_excess_nonnegative (B : Family b) (h : IsCovering B) (x y : Point) :
    0≤pointExcessMatrix B x y := by
  by_cases he : x=y
  · simp [pointExcessMatrix,he]
  · simp [pointExcessMatrix,he]
    have hcard : ({x,y} : Finset Point).card=2 := by simp [he]
    exact_mod_cast pair_min B h _ hcard

theorem point_excess_symmetric (B : Family b) (x y : Point) :
    pointExcessMatrix B x y=pointExcessMatrix B y x := by
  by_cases h : x=y
  · subst y; rfl
  · simp [pointExcessMatrix,h,Ne.symm h,pair_comm]

theorem incidence_row_sum (B : Family b) (h : IsCovering B) (hb : b≤120) (x : Point) :
    (∑ i : Fin b, incidenceMatrix B x i)=40 := by
  unfold incidenceMatrix
  rw [←sum_filter]
  have hmem : (univ.filter (fun i : Fin b => x∈B i))=through B {x} := by
    ext i
    simp [through]
  rw [hmem]
  simp [regular_if_le_120 B h hb x]

theorem incidence_col_sum (B : Family b) (h : IsCovering B) (i : Fin b) :
    (∑ x : Point, incidenceMatrix B x i)=40 := by
  unfold incidenceMatrix
  rw [←sum_filter]
  have hmem : (univ.filter (fun x : Point => x∈B i))=B i := by ext x; simp
  rw [hmem]
  simp [h.1 i]

theorem ones_intertwine (B : Family b) (h : IsCovering B) (hb : b≤120) :
    incidenceMatrix B * onesMatrix (Fin b) (Fin b) =
    onesMatrix Point Point * incidenceMatrix B := by
  ext x i
  simp only [Matrix.mul_apply,onesMatrix,mul_one,one_mul]
  rw [incidence_row_sum B h hb x,incidence_col_sum B h i]

theorem actual_intertwine (B : Family b) (h : IsCovering B) (hb : b≤120) :
    incidenceMatrix B*blockDeviationMatrix B = pointExcessMatrix B*incidenceMatrix B := by
  have he : incidenceMatrix B*((incidenceMatrix B).transpose*incidenceMatrix B)=
    (incidenceMatrix B*(incidenceMatrix B).transpose)*incidenceMatrix B := (Matrix.mul_assoc _ _ _).symm
  rw [gram_point_identity B h hb,gram_block_identity B h] at he
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,ones_intertwine B h hb] at he
  exact add_left_cancel he

#print axioms gram_point_identity
#print axioms gram_block_identity
#print axioms actual_intertwine
end DotLean001
