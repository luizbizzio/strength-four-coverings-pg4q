import DotLean001.Fractional
open Finset
open scoped BigOperators
namespace DotLean001

def supportDegree (E : Finset (Finset PLabel)) (v : PLabel) : Nat :=
 (E.filter (fun A => v ∈ A)).card
noncomputable def saturated (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ) : Finset PLabel :=
 univ.filter (fun v => load E w v=1)

theorem load_sum (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ)
    (hc : ∀ A∈E, A.card=4) :
    (∑ v : PLabel, load E w v) = 4*(∑ A ∈ E,w A) := by
  simp only [load]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [← sum_filter]
  have hf : (univ.filter (fun v : PLabel => v∈A))=A := by ext v; simp
  rw [hf]
  simp [hc A hA,nsmul_eq_mul]

theorem total_le_13_quarter (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ)
    (hc : ∀ A∈E, A.card=4) (hl : ∀ v,load E w v≤1) :
    (∑ A∈E,w A) ≤ 13/4 := by
  have h := load_sum E w hc
  have h1 : (∑ v : PLabel,load E w v) ≤ ∑ _v : PLabel,(1:ℝ) :=
    sum_le_sum (fun v _ => hl v)
  norm_num at h1
  linarith

-- This proves the numerical core of the extremal-support argument. The
-- existence of an extreme optimal matching with these properties must be
-- established separately; it is not assumed by the final target theorem.
theorem support_count_rigidity (m t incidence : Nat) (W : ℝ)
    (ht : m≤t) (ht13 : t≤13)
    (hi : incidence=4*m) (hid : 4*t ≤ incidence)
    (hw : 3<W) (hW : 4*W ≤ (t : ℝ)) : m=13 ∧ t=13 := by
  have htr : (t : ℝ) > 12 := by linarith
  have ht12 : t>12 := by exact_mod_cast htr
  omega

#print axioms load_sum
#print axioms total_le_13_quarter
#print axioms support_count_rigidity
end DotLean001
