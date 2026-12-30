import DotLean001.PlaneCanonicalGrid
open Finset
namespace DotLean001

def cyclePlus (a b : Fin 3) : Fin 3 := a+b
def cycleMinus (a b : Fin 3) : Fin 3 := (a+a)+b

-- Only 27 functions are inspected here, not arbitrary planes or Latin-square
-- pairs. This is an exhaustive definitional decision in Lean's kernel.
theorem deranged_row_classification :
    ∀ f : Fin 3 → Fin 3, Function.Injective f → (∀ b, f b≠b) →
      ((∀ b, f b=b+1) ∨ (∀ b, f b=b+2)) := by decide
theorem cyclePlus_rows : ∀ b, cyclePlus 0 b=b ∧ cyclePlus 1 b=b+1 ∧ cyclePlus 2 b=b+2 := by decide
theorem cycleMinus_rows : ∀ b, cycleMinus 0 b=b ∧ cycleMinus 1 b=b+2 ∧ cycleMinus 2 b=b+1 := by decide
theorem cycle_rows_distinct : ∀ b : Fin 3, b+1≠b+2 := by decide
theorem cycle_plus_not_self_ortho :
    ¬ Function.Injective (fun p : Fin 3 × Fin 3 =>
      (cyclePlus p.1 p.2,cyclePlus p.1 p.2)) := by decide
theorem cycle_minus_not_self_ortho :
    ¬ Function.Injective (fun p : Fin 3 × Fin 3 =>
      (cycleMinus p.1 p.2,cycleMinus p.1 p.2)) := by decide

theorem normalized_latin_classification (f : Fin 3 → Fin 3 → Fin 3)
    (hr : ∀ a, Function.Injective (f a))
    (hc : ∀ b, Function.Injective (fun a => f a b))
    (h0 : ∀ b, f 0 b=b) : f=cyclePlus ∨ f=cycleMinus := by
  have h1 : ∀ b, f 1 b≠b := by
    intro b he
    exact (by decide : (1:Fin 3)≠0) (hc b (he.trans (h0 b).symm))
  have h2 : ∀ b, f 2 b≠b := by
    intro b he
    exact (by decide : (2:Fin 3)≠0) (hc b (he.trans (h0 b).symm))
  rcases deranged_row_classification (f 1) (hr 1) h1 with h1p|h1m
  · rcases deranged_row_classification (f 2) (hr 2) h2 with h2p|h2m
    · exact False.elim ((by decide : (1:Fin 3)≠2)
        (hc 0 ((h1p 0).trans (h2p 0).symm)))
    · left
      funext a b
      fin_cases a
      · exact (h0 b).trans (cyclePlus_rows b).1.symm
      · exact (h1p b).trans (cyclePlus_rows b).2.1.symm
      · exact (h2m b).trans (cyclePlus_rows b).2.2.symm
  · rcases deranged_row_classification (f 2) (hr 2) h2 with h2p|h2m
    · right
      funext a b
      fin_cases a
      · exact (h0 b).trans (cycleMinus_rows b).1.symm
      · exact (h1m b).trans (cycleMinus_rows b).2.1.symm
      · exact (h2p b).trans (cycleMinus_rows b).2.2.symm
    · exact False.elim ((by decide : (1:Fin 3)≠2)
        (hc 0 ((h1m 0).trans (h2m 0).symm)))

theorem grid_latin_normal_forms {E : Finset Sig} (G : PlaneGrid E) :
    ∃ u v : Fin 3 ≃ Fin 3,
      ((∀ a b, G.third a b=u (cyclePlus a b)) ∧
        (∀ a b, G.fourth a b=v (cycleMinus a b))) ∨
      ((∀ a b, G.third a b=u (cycleMinus a b)) ∧
        (∀ a b, G.fourth a b=v (cyclePlus a b))) := by
  let u : Fin 3 ≃ Fin 3 := Equiv.ofBijective (G.third 0)
    ⟨G.third_row 0,Finite.surjective_of_injective (G.third_row 0)⟩
  let v : Fin 3 ≃ Fin 3 := Equiv.ofBijective (G.fourth 0)
    ⟨G.fourth_row 0,Finite.surjective_of_injective (G.fourth_row 0)⟩
  let C (a b : Fin 3) := u.symm (G.third a b)
  let D (a b : Fin 3) := v.symm (G.fourth a b)
  have hCr (a : Fin 3) : Function.Injective (C a) :=
    u.symm.injective.comp (G.third_row a)
  have hCc (b : Fin 3) : Function.Injective (fun a => C a b) :=
    u.symm.injective.comp (G.third_col b)
  have hDr (a : Fin 3) : Function.Injective (D a) :=
    v.symm.injective.comp (G.fourth_row a)
  have hDc (b : Fin 3) : Function.Injective (fun a => D a b) :=
    v.symm.injective.comp (G.fourth_col b)
  have hC0 (b : Fin 3) : C 0 b=b := by
    change u.symm (u b)=b
    simp
  have hD0 (b : Fin 3) : D 0 b=b := by
    change v.symm (v b)=b
    simp
  have hOrth : Function.Injective (fun p : Fin 3 × Fin 3 => (C p.1 p.2,D p.1 p.2)) := by
    intro p q he
    apply G.ortho
    apply Prod.ext
    · exact u.symm.injective (congrArg Prod.fst he)
    · exact v.symm.injective (congrArg Prod.snd he)
  have hu (a b : Fin 3) : G.third a b=u (C a b) := by
    change G.third a b=u (u.symm (G.third a b))
    simp
  have hv (a b : Fin 3) : G.fourth a b=v (D a b) := by
    change G.fourth a b=v (v.symm (G.fourth a b))
    simp
  refine ⟨u,v,?_⟩
  rcases normalized_latin_classification C hCr hCc hC0 with hCp|hCm
  · rcases normalized_latin_classification D hDr hDc hD0 with hDp|hDm
    · rw [hCp,hDp] at hOrth
      exact False.elim (cycle_plus_not_self_ortho hOrth)
    · left
      exact ⟨fun a b => by rw [hu,hCp],fun a b => by rw [hv,hDm]⟩
  · rcases normalized_latin_classification D hDr hDc hD0 with hDp|hDm
    · right
      exact ⟨fun a b => by rw [hu,hCm],fun a b => by rw [hv,hDp]⟩
    · rw [hCm,hDm] at hOrth
      exact False.elim (cycle_minus_not_self_ortho hOrth)

#print axioms deranged_row_classification
#print axioms normalized_latin_classification
#print axioms grid_latin_normal_forms
end DotLean001
