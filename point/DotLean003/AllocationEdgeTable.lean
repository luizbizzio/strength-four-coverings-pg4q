import DotLean003.AllocationCore
import DotLean003.AllocationCharges
namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

theorem ratio_le_floor {d dmax W W0 : ℝ} (hd0 : 0≤d) (hd : d≤dmax)
    (hW0 : 0<W0) (hW : W0≤W) :
    d/W ≤ dmax/W0 := by
  have hWp := hW0.trans_le hW
  have hdmax := hd0.trans hd
  exact (div_le_div_of_nonneg_right hd hWp.le).trans
    (div_le_div_of_nonneg_left hdmax hW0 hW)

section
variable {E : Type*} [DecidableEq E]

theorem source_four_two_ratio (s : Finset E) (delta : E→ℤ)
    (d : ℝ) (hd0 : 0≤d) (hd : d≤7)
    (hc : s.card=4) (hcross : 75≤∑ e∈s,(delta e:ℝ)) :
    d/(∑ e∈s,positiveWeight (delta e))*(block 4^2/2) ≤ 38 := by
  have hw := positive_weight_lower_bound s delta 75 (by omega) (by norm_num [hc]) hcross
  rw [hc] at hw
  norm_num at hw
  have hw' : (5325:ℝ)/8≤∑ e∈s,positiveWeight (delta e) := by
    convert hw using 1 <;> norm_num
  have hrate := ratio_le_floor hd0 hd (by norm_num : 0<(5325:ℝ)/8) hw'
  have hn : 0≤block 4^2/2 := by positivity
  exact (mul_le_mul_of_nonneg_right hrate hn).trans (by norm_num [block,rad])

theorem source_four_three_ratio (s : Finset E) (delta : E→ℤ)
    (d : ℝ) (hd0 : 0≤d) (hd : d≤1)
    (hc : s.card=9) (hcross : 55≤∑ e∈s,(delta e:ℝ)) :
    d/(∑ e∈s,positiveWeight (delta e))*(block 4^2/2) ≤ 26 := by
  have hw := positive_weight_lower_bound s delta 55 (by omega) (by norm_num [hc]) hcross
  rw [hc] at hw
  norm_num at hw
  have hw' : (1265:ℝ)/9≤∑ e∈s,positiveWeight (delta e) := by
    convert hw using 1 <;> norm_num
  have hrate := ratio_le_floor hd0 hd (by norm_num : 0<(1265:ℝ)/9) hw'
  have hn : 0≤block 4^2/2 := by positivity
  exact (mul_le_mul_of_nonneg_right hrate hn).trans (by norm_num [block,rad])

theorem source_five_two_ratio (s : Finset E) (delta : E→ℤ)
    (d : ℝ) (hd0 : 0≤d) (hd : d≤2)
    (hc : s.card=4) (hcross : 174≤∑ e∈s,(delta e:ℝ)) :
    d/(∑ e∈s,positiveWeight (delta e))*(block 5^2/2) ≤ 7 := by
  have hw := positive_weight_lower_bound s delta 174 (by omega) (by norm_num [hc]) hcross
  rw [hc] at hw
  norm_num at hw
  have hw' : (7395:ℝ)/2≤∑ e∈s,positiveWeight (delta e) := by
    convert hw using 1 <;> norm_num
  have hrate := ratio_le_floor hd0 hd (by norm_num : 0<(7395:ℝ)/2) hw'
  have hn : 0≤block 5^2/2 := by positivity
  exact (mul_le_mul_of_nonneg_right hrate hn).trans (by norm_num [block,rad])

/-- A uniform coefficient 38 across all source types, not summed
separately. At q=5 the stronger estimate 7 is available above. -/
theorem source_ratio_all_types (q : ℝ) (s : Finset E) (delta : E→ℤ)
    (d : ℝ) (hd0 : 0≤d)
    (htype :
      (q=4 ∧ s.card=4 ∧ d≤7 ∧ 75≤∑ e∈s,(delta e:ℝ)) ∨
      (q=4 ∧ s.card=9 ∧ d≤1 ∧ 55≤∑ e∈s,(delta e:ℝ)) ∨
      (q=5 ∧ s.card=4 ∧ d≤2 ∧ 174≤∑ e∈s,(delta e:ℝ))) :
    d/(∑ e∈s,positiveWeight (delta e))*(block q^2/2) ≤ 38 := by
  rcases htype with ⟨rfl,hc,hd,hcross⟩ | ⟨rfl,hc,hd,hcross⟩ |
      ⟨rfl,hc,hd,hcross⟩
  · exact source_four_two_ratio s delta d hd0 hd hc hcross
  · exact (source_four_three_ratio s delta d hd0 hd hc hcross).trans (by norm_num)
  · exact (source_five_two_ratio s delta d hd0 hd hc hcross).trans (by norm_num)

end

section
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- One ordered endpoint pair per fixed source in each direction gives
a single upper bound on the combined count. -/
theorem combined_orientation_count (A B : Finset P) (S R : Finset (Finset P))
    (x y x' y' : Finset P→P) (k : ℕ)
    (hA : A.card=k) (hB : B.card=k)
    (hs : ∀ p∈S,p={x p,y p})
    (hx : ∀ p∈S,x p∈A∩B) (hy : ∀ p∈S,y p∈A\B)
    (hr : ∀ p∈R,p={x' p,y' p})
    (hx' : ∀ p∈R,x' p∈B∩A) (hy' : ∀ p∈R,y' p∈B\A) :
    (S.card:ℝ)+(R.card:ℝ) ≤ (k:ℝ)^2/2 := by
  have h1 := cross_orientation_count A B S x y hs hx hy
  have h2 := cross_orientation_count B A R x' y' hr hx' hy'
  let u := (A∩B).card
  have hA' : A\B=A\(A∩B) := by ext z; simp <;> tauto
  have hB' : B\A=B\(B∩A) := by ext z; simp <;> tauto
  rw [hA',card_sdiff inter_subset_left,hA] at h1
  rw [hB',card_sdiff inter_subset_left,hB,inter_comm B A] at h2
  change S.card ≤ u*(k-u) at h1
  change R.card ≤ u*(k-u) at h2
  have hu : u≤k := by
    have h := card_le_card (inter_subset_left : A∩B⊆A)
    rwa [hA] at h
  have h1R : (S.card:ℝ) ≤ ((u*(k-u):ℕ):ℝ) := by exact_mod_cast h1
  have h2R : (R.card:ℝ) ≤ ((u*(k-u):ℕ):ℝ) := by exact_mod_cast h2
  rw [Nat.cast_mul,Nat.cast_sub hu] at h1R h2R
  have h := orientation_slots_bound (u:ℝ) (k:ℝ)
  nlinarith

end

#print axioms source_ratio_all_types
#print axioms combined_orientation_count
end
end DotLean003.Allocation
