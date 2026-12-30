import DotLean001.FractionalSupport
open Finset
open scoped BigOperators
namespace DotLean001

-- Repeated four-signatures count with multiplicity. The construction
-- is a fractional matching on distinct signatures, with weight c(A)/d.
theorem occurrence_fractional_matching
    (E : Finset (Finset PLabel)) (c : Finset PLabel→Nat) (d : Nat)
    (hd : 0<d) (hdeg : ∀ v : PLabel,(∑ A∈E,if v∈A then c A else 0)≤d)
    (hc : 3*d<∑ A∈E,c A) :
    ∃ w : Finset PLabel→ℝ, (∀ A∈E,0≤w A) ∧ (∀ v,load E w v≤1) ∧
      3<∑ A∈E,w A := by
  have hdp : (0:ℝ)<d := by exact_mod_cast hd
  refine ⟨fun A => (c A:ℝ)/d, ?_, ?_, ?_⟩
  · intro A hA; positivity
  · intro v
    unfold load
    have he (A : Finset PLabel) :
      (if v∈A then ((c A:ℝ)/(d:ℝ)) else 0) =
        (if v∈A then (c A:ℝ) else 0)/(d:ℝ) := by
      split <;> simp
    simp_rw [he,←sum_div]
    apply (div_le_iff₀ hdp).mpr
    have hh : (∑ A∈E,if v∈A then (c A:ℝ) else 0)≤(d:ℝ) := by
      have hc := hdeg v
      exact_mod_cast hc
    simpa using hh
  · rw [←sum_div]
    apply (lt_div_iff₀ hdp).mpr
    exact_mod_cast hc

-- One extra feasible weight increment at an occurrence avoiding saturated labels.
theorem fractional_increment (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (A : Finset PLabel) (hA : A∈E) (ε : ℝ) (he : 0<ε)
    (hw : ∀ B∈E,0≤w B) (hl : ∀ v,load E w v≤1)
    (hslack : ∀ v∈A,load E w v+ε≤1) :
    ∃ w' : Finset PLabel→ℝ,(∀ B∈E,0≤w' B) ∧ (∀ v,load E w' v≤1) ∧
      (∑ B∈E,w' B)=(∑ B∈E,w B)+ε := by
  classical
  let w' := fun B => w B + if B=A then ε else 0
  have hload (v : PLabel) : load E w' v = load E w v + if v∈A then ε else 0 := by
    unfold load w'
    have hterm (B : Finset PLabel) :
      (if v∈B then w B+(if B=A then ε else 0) else 0) =
      (if v∈B then w B else 0)+(if B=A ∧ v∈A then ε else 0) := by
      by_cases heq : B=A
      · subst B; simp
        split <;> simp_all
      · simp [heq]
    simp_rw [hterm,sum_add_distrib]
    by_cases hv : v∈A <;> simp [hv,hA]
  refine ⟨w', ?_, ?_, ?_⟩
  · intro B hB
    dsimp [w']
    split <;> linarith [hw B hB]
  · intro v
    rw [hload]
    by_cases hv : v∈A
    · simpa [hv] using hslack v hv
    · simpa [hv] using hl v
  · dsimp [w']
    rw [sum_add_distrib]
    simp [hA]
#print axioms occurrence_fractional_matching
#print axioms fractional_increment
end DotLean001
