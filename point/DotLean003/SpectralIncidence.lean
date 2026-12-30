import DotLean003.Parameters
import DotLean003.SpectralGeneric

namespace DotLean003.Spectral
open Finset Matrix
open scoped BigOperators
open DotLean002

abbrev Pt (q : ℕ) := Fin (DotLean003.v q)
abbrev Family (q : ℕ) := Pt q → Finset (Pt q)

/-- Only the properties obtained by extension-counting and regularity; no
geometry, simplicity, or regular intersection hypothesis is imposed. -/
structure Regular (q : ℕ) (B : Family q) : Prop where
  uniform : ∀ i, (B i).card = k q
  degree : ∀ x, (through B {x}).card = k q
  pairMin : ∀ x y, x ≠ y → r q ≤ (through B ({x,y} : Finset (Pt q))).card

variable {q : ℕ}

def incidence (B : Family q) : Matrix (Pt q) (Pt q) ℝ :=
  fun x i => if x ∈ B i then 1 else 0

def Phi (B : Family q) : Matrix (Pt q) (Pt q) ℝ :=
  fun x y => if x=y then 0 else ((through B ({x,y} : Finset (Pt q))).card:ℝ) - (r q:ℝ)

def Delta (B : Family q) : Matrix (Pt q) (Pt q) ℝ :=
  fun i j => if i=j then 0 else ((B i ∩ B j).card:ℝ) - (r q:ℝ)

theorem k_cast (q : ℕ) :
    (k q:ℝ) = (q:ℝ)^3+(r q:ℝ) := by
  rw [k_expansion]
  unfold r
  push_cast
  ring

theorem parameter_balance (q : ℕ) :
    (k q:ℝ)^2 - (v q:ℝ)*(r q:ℝ) - (q:ℝ)^3 = (r q:ℝ) := by
  unfold v k r
  push_cast
  ring

theorem rank_gap (hq : 4 ≤ q) : (r q:ℝ) < (q:ℝ)^3 := by
  have H : (4:ℝ) ≤ q := by exact_mod_cast hq
  unfold r
  push_cast
  have h1 := mul_nonneg (show 0 ≤ (q:ℝ)-4 by linarith) (sq_nonneg (q:ℝ))
  have h2 := mul_nonneg (show 0 ≤ (q:ℝ)-4 by linarith) (show 0 ≤ (q:ℝ) by positivity)
  nlinarith only [H,h1,h2,sq_nonneg ((q:ℝ)-4)]

theorem point_gram_entry (B : Family q) (x y : Pt q) :
    (incidence B * (incidence B).transpose) x y =
      ((through B ({x,y} : Finset (Pt q))).card : ℝ) := by
  rw [Matrix.mul_apply]
  have h : ∀ i : Pt q, incidence B x i * (incidence B).transpose i y =
      (if ({x,y} : Finset (Pt q)) ⊆ B i then (1:ℝ) else 0) := by
    intro i
    by_cases hx : x∈B i <;> by_cases hy : y∈B i <;>
      simp [incidence,Matrix.transpose_apply,hx,hy,insert_subset_iff]
  simp_rw [h,←sum_filter]
  simp [through,nsmul_eq_mul]

theorem block_gram_entry (B : Family q) (i j : Pt q) :
    ((incidence B).transpose * incidence B) i j =
      ((B i ∩ B j).card : ℝ) := by
  rw [Matrix.mul_apply]
  have h : ∀ x : Pt q, (incidence B).transpose i x * incidence B x j =
      (if x∈B i ∩ B j then (1:ℝ) else 0) := by
    intro x
    by_cases hi : x∈B i <;> by_cases hj : x∈B j <;>
      simp [incidence,Matrix.transpose_apply,hi,hj]
  simp_rw [h,←sum_filter]
  simp [nsmul_eq_mul]
  congr 1
  ext x
  simp

theorem point_gram_identity (B : Family q) (h : Regular q B) :
    incidence B*(incidence B).transpose =
      ((q:ℝ)^3) • (1 : Matrix (Pt q) (Pt q) ℝ) +
      (r q:ℝ) • onesMatrix (Pt q) (Pt q) + Phi B := by
  ext x y
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases he : x=y
  · subst y
    rw [point_gram_entry]
    have hd : ({x,x} : Finset (Pt q)) = {x} := by simp
    rw [hd,h.degree]
    simp [Phi,onesMatrix,Matrix.one_apply,k_cast]
  · rw [point_gram_entry]
    simp [Phi,onesMatrix,Matrix.one_apply,he]

theorem block_gram_identity (B : Family q) (h : Regular q B) :
    (incidence B).transpose*incidence B =
      ((q:ℝ)^3) • (1 : Matrix (Pt q) (Pt q) ℝ) +
      (r q:ℝ) • onesMatrix (Pt q) (Pt q) + Delta B := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases he : i=j
  · subst j
    rw [block_gram_entry,inter_self,h.uniform]
    simp [Delta,onesMatrix,Matrix.one_apply,k_cast]
  · rw [block_gram_entry]
    simp [Delta,onesMatrix,Matrix.one_apply,he]

theorem point_excess_nonnegative (B : Family q) (h : Regular q B) (x y : Pt q) :
    0≤Phi B x y := by
  by_cases he : x=y
  · simp [Phi,he]
  · simp only [Phi,he,if_false,sub_nonneg]
    exact_mod_cast h.pairMin x y he

theorem point_excess_symmetric (B : Family q) (x y : Pt q) :
    Phi B x y = Phi B y x := by
  by_cases h : x=y
  · subst y; rfl
  · simp [Phi,h,Ne.symm h,pair_comm]

theorem block_deviation_symmetric (B : Family q) (i j : Pt q) :
    Delta B i j=Delta B j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [Delta,h,Ne.symm h,inter_comm]

theorem block_deviation_hermitian (B : Family q) : (Delta B).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [Matrix.conjTranspose_apply,star_trivial,block_deviation_symmetric B j i]

theorem incidence_row_sum (B : Family q) (h : Regular q B) (x : Pt q) :
    (∑ i : Pt q, incidence B x i)=(k q:ℝ) := by
  unfold incidence
  rw [←sum_filter]
  have hmem : (univ.filter (fun i : Pt q => x∈B i))=through B {x} := by
    ext i
    simp [through]
  rw [hmem]
  simp [h.degree]

theorem incidence_col_sum (B : Family q) (h : Regular q B) (i : Pt q) :
    (∑ x : Pt q, incidence B x i)=(k q:ℝ) := by
  unfold incidence
  rw [←sum_filter]
  have hmem : (univ.filter (fun x : Pt q => x∈B i))=B i := by ext x; simp
  rw [hmem]
  simp [h.uniform]

theorem ones_intertwine (B : Family q) (h : Regular q B) :
    incidence B * onesMatrix (Pt q) (Pt q) =
    onesMatrix (Pt q) (Pt q) * incidence B := by
  ext x i
  simp only [Matrix.mul_apply,onesMatrix,mul_one,one_mul]
  rw [incidence_row_sum B h x,incidence_col_sum B h i]

theorem actual_intertwine (B : Family q) (h : Regular q B) :
    incidence B*Delta B = Phi B*incidence B := by
  have he : incidence B*((incidence B).transpose*incidence B)=
    (incidence B*(incidence B).transpose)*incidence B := (Matrix.mul_assoc _ _ _).symm
  rw [point_gram_identity B h,block_gram_identity B h] at he
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,ones_intertwine B h] at he
  exact add_left_cancel he

theorem point_gram_row_sum (B : Family q) (h : Regular q B) (x : Pt q) :
    (∑ y : Pt q, (incidence B*(incidence B).transpose) x y)=(k q:ℝ)^2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_comm]
  simp_rw [←mul_sum, incidence_col_sum B h, ←sum_mul, incidence_row_sum B h x]
  ring

theorem block_gram_row_sum (B : Family q) (h : Regular q B) (i : Pt q) :
    (∑ j : Pt q, ((incidence B).transpose*incidence B) i j)=(k q:ℝ)^2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_comm]
  simp_rw [←mul_sum, incidence_row_sum B h, ←sum_mul, incidence_col_sum B h i]
  ring

theorem point_excess_row_sum (B : Family q) (h : Regular q B) (x : Pt q) :
    (∑ y : Pt q, Phi B x y)=(r q:ℝ) := by
  have ht (y : Pt q) : Phi B x y =
      (incidence B*(incidence B).transpose) x y-(r q:ℝ)-
        (if x=y then (q:ℝ)^3 else 0) := by
    rw [point_gram_entry]
    by_cases he : x=y
    · subst y
      have hd : ({x,x} : Finset (Pt q)) = {x} := by simp
      rw [hd,h.degree]
      simp [Phi,k_cast]
    · simp [Phi,he]
  simp_rw [ht,sum_sub_distrib]
  rw [point_gram_row_sum B h x]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hdiag : (∑ y : Pt q, if x=y then (q:ℝ)^3 else 0)=(q:ℝ)^3 := by
    rw [sum_eq_single x]
    · simp
    · intro y _ hne
      simp [Ne.symm hne]
    · simp
  rw [hdiag]
  exact parameter_balance q

theorem block_deviation_row_sum (B : Family q) (h : Regular q B) (i : Pt q) :
    (∑ j : Pt q, Delta B i j)=(r q:ℝ) := by
  have ht (j : Pt q) : Delta B i j =
      ((incidence B).transpose*incidence B) i j-(r q:ℝ)-
        (if i=j then (q:ℝ)^3 else 0) := by
    rw [block_gram_entry]
    by_cases he : i=j
    · subst j
      rw [inter_self,h.uniform]
      simp [Delta,k_cast]
    · simp [Delta,he]
  simp_rw [ht,sum_sub_distrib]
  rw [block_gram_row_sum B h i]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hdiag : (∑ j : Pt q, if i=j then (q:ℝ)^3 else 0)=(q:ℝ)^3 := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hne
      simp [Ne.symm hne]
    · simp
  rw [hdiag]
  exact parameter_balance q

theorem actual_incidence_det_unit (hq : 4 ≤ q) (B : Family q) (h : Regular q B) :
    IsUnit (incidence B).det :=
  det_unit_of_gram_pos _ (gram_posdef_of_excess (incidence B) (Phi B)
    ((q:ℝ)^3) (r q:ℝ) (point_gram_identity B h) (by positivity) (rank_gap hq)
    (point_excess_nonnegative B h) (point_excess_row_sum B h) (point_excess_symmetric B))

theorem actual_block_quadratic_bound (hq : 4 ≤ q) (B : Family q) (h : Regular q B)
    (x : Pt q → ℝ) :
    -(r q:ℝ)*normSq x ≤ quad (Delta B) x ∧ quad (Delta B) x ≤ (r q:ℝ)*normSq x :=
  spectral_quadratic_transfer (incidence B) (Phi B) (Delta B) ((q:ℝ)^3) (r q:ℝ)
    (point_gram_identity B h) (by positivity) (rank_gap hq)
    (point_excess_nonnegative B h) (point_excess_row_sum B h) (point_excess_symmetric B)
    (actual_intertwine B h) (block_deviation_hermitian B) x

/-- Half the ordered sum: zero diagonal and symmetry ensure this is exactly
the manuscript's sum over distinct unordered label pairs. -/
noncomputable def d (B : Family q) (T : Finset (Pt q)) : ℝ :=
    (∑ i∈T, ∑ j∈T, Delta B i j)/2

theorem deviation_le (hq : 4 ≤ q) (B : Family q) (h : Regular q B) (T : Finset (Pt q)) :
    d B T ≤ (r q:ℝ)*(T.card:ℝ)/2 := by
  have hp := (actual_block_quadratic_bound hq B h (indicatorReal T)).2
  rw [quad_indicator, normSq_indicator] at hp
  unfold d
  linarith

theorem pair_deviation_entry_bound (hq : 4 ≤ q) (B : Family q) (h : Regular q B)
    (i j : Pt q) (hne : i ≠ j) :
    Delta B i j ≤ (r q:ℝ) := by
  have hp := deviation_le hq B h ({i,j} : Finset (Pt q))
  have he : d B ({i,j} : Finset (Pt q)) = Delta B i j := by
    unfold d
    have hij : i ∉ ({j}:Finset (Pt q)) := by simpa using hne
    rw [sum_insert hij]
    have hd (a : Pt q) : Delta B a a = 0 := by simp [Delta]
    simp [sum_insert hij, hd, block_deviation_symmetric B j i]
    <;> ring
  rw [he] at hp
  simp [hne] at hp
  linarith

theorem block_intersection_le_two_r (hq : 4 ≤ q) (B : Family q) (h : Regular q B)
    (i j : Pt q) (hne : i ≠ j) :
    (B i ∩ B j).card ≤ 2*r q := by
  have hp := pair_deviation_entry_bound hq B h i j hne
  simp only [Delta,hne,if_false] at hp
  exact_mod_cast (show ((B i ∩ B j).card:ℝ) ≤ (2:ℝ)*(r q:ℝ) by linarith)

#print axioms actual_incidence_det_unit
#print axioms actual_block_quadratic_bound
#print axioms deviation_le
#print axioms block_intersection_le_two_r
end DotLean003.Spectral
