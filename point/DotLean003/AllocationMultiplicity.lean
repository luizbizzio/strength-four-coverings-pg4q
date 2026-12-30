import DotLean003.AllocationArithmetic
namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

section
variable {I C : Type*} [DecidableEq I] [DecidableEq C]

def indicator (families : C → Finset I) (x : I) (c : C) : ℝ :=
  if x ∈ families c then 1 else 0

def load (families : C → Finset I) (cs : Finset C) (x : I) : ℝ :=
  ∑ c∈cs, indicator families x c

theorem indicator_sum (families : C → Finset I) (U : Finset I) (c : C)
    (hc : families c ⊆ U) : ∑ i∈U,indicator families i c = ((families c).card:ℝ) := by
  have he : U.filter (fun i=>i∈families c) = families c := by
    ext i
    simp only [mem_filter]
    exact ⟨fun hi=>hi.2, fun hi=>⟨hc hi,hi⟩⟩
  unfold indicator
  rw [←sum_filter,he]
  simp

theorem indicator_product_sum (families : C → Finset I) (U : Finset I) (a b : C)
    (ha : families a ⊆ U) :
    ∑ i∈U,indicator families i a*indicator families i b =
      (((families a∩families b).card):ℝ) := by
  have he : U.filter (fun i=>i∈families a ∧ i∈families b) =
      families a∩families b := by
    ext i
    simp only [mem_filter,mem_inter]
    exact ⟨fun h=>h.2, fun h=>⟨ha h.1,h⟩⟩
  have hterm (i : I) : indicator families i a*indicator families i b =
      (if i∈families a ∧ i∈families b then 1 else 0) := by
    unfold indicator
    by_cases h1 : i∈families a <;> by_cases h2 : i∈families b <;> simp [h1,h2]
  simp_rw [hterm]
  simp [←sum_filter,he]

theorem core_load_sum (families : C → Finset I) (U : Finset I) (cs : Finset C)
    (hU : ∀ c∈cs, families c ⊆ U) (r : ℝ)
    (hsize : ∀ c∈cs, ((families c).card:ℝ) = r) :
    (∑ i∈U,load families cs i) = (cs.card:ℝ)*r := by
  unfold load
  rw [sum_comm]
  calc
    _ = ∑ c∈cs,r := by
      apply sum_congr rfl
      intro c hc
      exact (indicator_sum families U c (hU c hc)).trans (hsize c hc)
    _ = _ := by simp [nsmul_eq_mul]

theorem core_load_square_sum (families : C → Finset I) (U : Finset I) (cs : Finset C)
    (hU : ∀ c∈cs, families c ⊆ U) :
    (∑ i∈U,(load families cs i)^2) =
      ∑ a∈cs,∑ b∈cs,((families a∩families b).card:ℝ) := by
  calc
    _ = ∑ i∈U,∑ a∈cs,∑ b∈cs, indicator families i a*indicator families i b := by
      apply sum_congr rfl
      intro i hi
      simp only [load,pow_two,sum_mul,mul_sum]
      rw [sum_comm]
    _ = ∑ a∈cs,∑ b∈cs,∑ i∈U,indicator families i a*indicator families i b := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      exact indicator_product_sum families U a b (hU a ha)

theorem core_load_square_bound (families : C → Finset I) (U : Finset I)
    (cs : Finset C) (hU : ∀ c∈cs, families c ⊆ U)
    (r L : ℝ) (hsize : ∀ c∈cs, ((families c).card:ℝ) = r)
    (hover : ∀ a∈cs, ∀ b∈cs, a ≠ b → ((families a∩families b).card:ℝ) ≤ L) :
    ∑ i∈U,(load families cs i)^2 ≤
      (cs.card:ℝ)*(r+((cs.card:ℝ)-1)*L) := by
  rw [core_load_square_sum families U cs hU]
  have hb (a : C) (ha : a∈cs) :
      (∑ b∈cs, ((families a∩families b).card:ℝ)) ≤ r+((cs.card:ℝ)-1)*L := by
    have he := sum_erase_add cs (fun b => ((families a∩families b).card:ℝ)) ha
    change (∑ b∈cs.erase a, ((families a∩families b).card:ℝ))+
      ((families a∩families a).card:ℝ)=∑ b∈cs,((families a∩families b).card:ℝ) at he
    rw [inter_self,hsize a ha] at he
    have hh : (∑ b∈cs.erase a, ((families a∩families b).card:ℝ)) ≤
        (∑ _b∈cs.erase a,L) := by
      apply sum_le_sum
      intro b hb
      exact hover a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
    have hc : ((cs.erase a).card:ℝ) = (cs.card:ℝ)-1 := by
      rw [card_erase_of_mem ha, Nat.cast_sub (card_pos.mpr ⟨a,ha⟩)]
      norm_num
    simp only [sum_const,nsmul_eq_mul,hc] at hh
    linarith
  calc
    _ ≤ ∑ _a∈cs,(r+((cs.card:ℝ)-1)*L) := sum_le_sum hb
    _ = _ := by simp [nsmul_eq_mul] <;> ring

/-- Finite incidence proof that at most eight pairwise-low-overlap cores
fit into the label set of one positive pair. -/
theorem at_most_eight_cores (families : C → Finset I) (U : Finset I)
    (cs : Finset C) (hU : ∀ c∈cs, families c ⊆ U)
    (r L : ℝ) (hr : 0 < r) (hUsize : (U.card:ℝ) ≤ 2*r)
    (hsize : ∀ c∈cs, ((families c).card:ℝ) = r)
    (hover : ∀ a∈cs, ∀ b∈cs, a ≠ b → ((families a∩families b).card:ℝ) ≤ L)
    (hL : 7*L ≤ 3*r) :
    cs.card ≤ 8 := by
  by_cases hz : cs.card=0
  · omega
  have hcp : 0 < (cs.card:ℝ) := by exact_mod_cast (show 0 < cs.card by omega)
  have hnon : 0 ≤ ∑ i∈U,(load families cs i)^2 :=
    sum_nonneg (fun i hi=>sq_nonneg _)
  have hc := finite_cauchy_squares U (load families cs)
  rw [core_load_sum families U cs hU r hsize] at hc
  have hb := core_load_square_bound families U cs hU r L hsize hover
  have hh := mul_le_mul_of_nonneg_right hUsize hnon
  have hh2 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*r)
  have hfin := hc.trans (hh.trans hh2)
  have hpre : (cs.card:ℝ)^2*r/2 ≤ (cs.card:ℝ)*r+(cs.card:ℝ)*((cs.card:ℝ)-1)*L := by
    by_contra! hn
    have hmul := mul_pos (show 0 < 2*r by positivity) (sub_pos.mpr hn)
    nlinarith
  exact_mod_cast core_count_le_eight hr hcp hL hpre

end

#print axioms at_most_eight_cores
end
end DotLean003.Allocation
