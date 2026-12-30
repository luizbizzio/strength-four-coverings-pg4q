import DotLean003.SpectralIncidence
open Finset
open scoped BigOperators
namespace DotLean003.Signed

variable {α : Type*} [DecidableEq α]

def orderedPairs (s : Finset α) : Finset (α×α) :=
  (s.product s).filter (fun p => p.1≠p.2)
theorem ordered_pair_mem (s : Finset α) (x y : α) :
  (x,y)∈orderedPairs s ↔ x∈s ∧ y∈s ∧ x≠y := by
  simp [orderedPairs,and_assoc]
theorem ordered_pairs_card (s : Finset α) :
    (orderedPairs s).card=s.card*(s.card-1) := by
  have hset : orderedPairs s=s.biUnion (fun x => (s.erase x).image (fun y => (x,y))) := by
    ext p
    rcases p with ⟨x,y⟩
    simp [ordered_pair_mem,mem_biUnion,mem_erase] <;> tauto
  rw [hset,card_biUnion]
  · have he : (∑ x∈s, ((s.erase x).image (fun y => (x,y))).card)=∑ _x∈s,(s.card-1) := by
      apply sum_congr rfl
      intro x hx
      rw [card_image_of_injective _ (fun a b h => congrArg Prod.snd h),card_erase_of_mem hx]
    rw [he]
    simp [Nat.mul_comm]
  · intro a ha b hb hab
    simp only [Function.onFun,disjoint_left]
    intro z hza hzb
    obtain ⟨x,hx,he⟩ := mem_image.mp hza
    obtain ⟨y,hy,hf⟩ := mem_image.mp hzb
    exact hab ((congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm)

theorem weighted_ordered_intersection {q : ℕ} (B : Spectral.Family q) (w : Spectral.Pt q × Spectral.Pt q → ℤ) :
  (∑ p∈orderedPairs (univ : Finset (Spectral.Pt q)),
    ∑ ij : Spectral.Pt q × Spectral.Pt q,
      if p.1∈B ij.1 ∩ B ij.2 ∧ p.2∈B ij.1 ∩ B ij.2 then w ij else 0) =
   ∑ ij : Spectral.Pt q × Spectral.Pt q, ((B ij.1∩B ij.2).card : ℤ)*(((B ij.1∩B ij.2).card : ℤ)-1)*w ij := by
  rw [sum_comm]
  apply sum_congr rfl
  intro ij hij
  rw [←sum_filter]
  have he :
    (orderedPairs (univ : Finset (Spectral.Pt q))).filter
      (fun p => p.1∈B ij.1∩B ij.2 ∧ p.2∈B ij.1∩B ij.2) =
    orderedPairs (B ij.1∩B ij.2) := by
    ext p
    rcases p with ⟨x,y⟩
    simp [ordered_pair_mem,and_assoc,and_left_comm,and_comm]
  rw [he]
  simp only [sum_const,nsmul_eq_mul,ordered_pairs_card]
  by_cases hz : (B ij.1∩B ij.2).card=0
  · simp [hz]
  · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤(B ij.1∩B ij.2).card),Nat.cast_one]


variable {q : ℕ}

/-- Integer deviation on an ordered pair. The diagonal is zero. -/
def devZ (B : Spectral.Family q) (ij : Spectral.Pt q × Spectral.Pt q) : ℤ :=
  if ij.1=ij.2 then 0 else ((B ij.1 ∩ B ij.2).card:ℤ)-(r q:ℤ)

theorem devZ_real (B : Spectral.Family q) (i j : Spectral.Pt q) :
    (devZ B (i,j):ℝ)=Spectral.Delta B i j := by
  by_cases h : i=j <;> simp [devZ,Spectral.Delta,h]

theorem devZ_row_sum (B : Spectral.Family q) (h : Spectral.Regular q B)
    (i : Spectral.Pt q) : (∑ j : Spectral.Pt q, devZ B (i,j))=(r q:ℤ) := by
  have hc : ((∑ j : Spectral.Pt q, devZ B (i,j) : ℤ):ℝ)=(r q:ℝ) := by
    push_cast
    simp_rw [devZ_real]
    exact Spectral.block_deviation_row_sum B h i
  exact_mod_cast hc

theorem devZ_total (B : Spectral.Family q) (h : Spectral.Regular q B) :
    (∑ ij : Spectral.Pt q × Spectral.Pt q,devZ B ij) = (v q:ℤ)*(r q:ℤ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [devZ_row_sum B h]
  simp [Spectral.Pt,nsmul_eq_mul]

/-- The doubled pair remainder; multiplication by two avoids division with
negative integral deviations. -/
def residual (R t : ℤ) : ℤ := (2*R+t)*t*(t-1)

theorem residual_nonnegative {R t : ℤ} (hr : 0 ≤ R) (ht : -R ≤ t) :
    0 ≤ residual R t := by
  have hf : 0 ≤ 2*R+t := by linarith
  have hh : 0 ≤ t*(t-1) := by
    by_cases h : t ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  unfold residual
  rw [mul_assoc]
  exact mul_nonneg hf hh

theorem residual_eq_zero_iff {R t : ℤ} (hr : 0 < R) (ht : -R ≤ t) :
    residual R t = 0 ↔ t=0 ∨ t=1 := by
  have hp : 0 < 2*R+t := by linarith
  unfold residual
  rw [mul_assoc, mul_eq_zero, mul_eq_zero]
  constructor
  · intro h
    rcases h with h | h | h
    · omega
    · exact Or.inl h
    · exact Or.inr (by omega)
  · intro h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by omega))

theorem devZ_ge_neg_r (B : Spectral.Family q)
    (ij : Spectral.Pt q × Spectral.Pt q) : -(r q:ℤ) ≤ devZ B ij := by
  unfold devZ
  split <;> omega

/-- Ordered point and label pairs are used throughout. This is exactly four
times manuscript Proposition 2.2; no unordered-pair normalization or
integrality assumption is hidden in the calculation. -/
theorem signed_intersection_identity (B : Spectral.Family q)
    (h : Spectral.Regular q B) :
    (∑ p∈orderedPairs (univ : Finset (Spectral.Pt q)),
      ∑ ij : Spectral.Pt q × Spectral.Pt q,
      if p.1∈B ij.1∩B ij.2 ∧ p.2∈B ij.1∩B ij.2 then devZ B ij else 0) =
    ((r q:ℤ)+1)*(r q:ℤ)*((v q:ℤ)*(r q:ℤ)) +
      ∑ ij : Spectral.Pt q × Spectral.Pt q, residual (r q:ℤ) (devZ B ij) := by
  rw [weighted_ordered_intersection]
  have hterm (ij : Spectral.Pt q × Spectral.Pt q) :
     ((B ij.1∩B ij.2).card:ℤ)*(((B ij.1∩B ij.2).card:ℤ)-1)*devZ B ij =
      ((r q:ℤ)+1)*(r q:ℤ)*devZ B ij + residual (r q:ℤ) (devZ B ij) := by
    unfold devZ
    by_cases he : ij.1=ij.2
    · simp [he,residual]
    · simp [he,residual]
      ring
  simp_rw [hterm,sum_add_distrib,←mul_sum]
  rw [devZ_total B h]

theorem signed_remainder_nonnegative (B : Spectral.Family q) :
    0 ≤ (∑ ij : Spectral.Pt q × Spectral.Pt q, residual (r q:ℤ) (devZ B ij)) :=
  sum_nonneg (fun ij _ => residual_nonnegative (by positivity) (devZ_ge_neg_r B ij))

theorem zero_remainder_forces_01 (B : Spectral.Family q)
    (hz : (∑ ij : Spectral.Pt q × Spectral.Pt q,
      residual (r q:ℤ) (devZ B ij)) = 0) :
    ∀ ij : Spectral.Pt q × Spectral.Pt q, devZ B ij = 0 ∨ devZ B ij = 1 := by
  have hr : 0 < (r q:ℤ) := by unfold r; positivity
  intro ij
  apply (residual_eq_zero_iff hr (devZ_ge_neg_r B ij)).mp
  apply le_antisymm _ (residual_nonnegative (by positivity) (devZ_ge_neg_r B ij))
  calc
    _ ≤ ∑ z : Spectral.Pt q × Spectral.Pt q, residual (r q:ℤ) (devZ B z) :=
      single_le_sum (fun z _ => residual_nonnegative (by positivity) (devZ_ge_neg_r B z))
        (mem_univ ij)
    _ = 0 := hz

/-- Identify the summand of the exact signed identity with the real
quadratic deviation d of the point-pair link. -/
theorem signed_pair_as_link (B : Spectral.Family q)
    (p : Spectral.Pt q × Spectral.Pt q) :
    ((∑ ij : Spectral.Pt q × Spectral.Pt q,
      if p.1∈B ij.1∩B ij.2 ∧ p.2∈B ij.1∩B ij.2 then devZ B ij else 0 : ℤ):ℝ) =
      2*Spectral.d B (DotLean002.through B {p.1,p.2}) := by
  let T := DotLean002.through B ({p.1,p.2}:Finset (Spectral.Pt q))
  have hmem (i j : Spectral.Pt q) :
      (p.1∈B i∩B j ∧ p.2∈B i∩B j) ↔ (i∈T ∧ j∈T) := by
    simp only [T,DotLean002.through,mem_filter,mem_univ,true_and,insert_subset_iff,
      singleton_subset_iff,mem_inter]
    tauto
  push_cast
  rw [Fintype.sum_prod_type]
  simp_rw [hmem,devZ_real]
  have hinner (i : Spectral.Pt q) :
      (∑ j : Spectral.Pt q, if i∈T ∧ j∈T then Spectral.Delta B i j else 0) =
        if i∈T then ∑ j∈T,Spectral.Delta B i j else 0 := by
    by_cases hi : i∈T
    · simp [hi,←sum_filter]
    · simp [hi]
  simp_rw [hinner,←sum_filter]
  have hT : (univ.filter (fun i : Spectral.Pt q => i∈T)) = T := by ext i; simp
  rw [hT]
  change (∑ i∈T,∑ j∈T,Spectral.Delta B i j) = 2*Spectral.d B T
  unfold Spectral.d
  ring

theorem signed_link_identity (B : Spectral.Family q) (h : Spectral.Regular q B) :
    (∑ p∈orderedPairs (univ : Finset (Spectral.Pt q)),
      2*Spectral.d B (DotLean002.through B {p.1,p.2})) =
    ((r q:ℝ)+1)*(r q:ℝ)*((v q:ℝ)*(r q:ℝ)) +
      ∑ ij : Spectral.Pt q × Spectral.Pt q, (residual (r q:ℤ) (devZ B ij):ℝ) := by
  have hs := congrArg (fun n : ℤ => (n:ℝ)) (signed_intersection_identity B h)
  dsimp only at hs
  rw [Int.cast_sum] at hs
  simp_rw [signed_pair_as_link] at hs
  push_cast at hs
  exact hs

#print axioms signed_intersection_identity
#print axioms signed_link_identity
#print axioms signed_remainder_nonnegative
#print axioms zero_remainder_forces_01
end DotLean003.Signed
