import DotLean001.PlaneFacts
open Finset
namespace DotLean001
theorem choices9_eq : typedChoices 9 = {univ} := by
  ext S
  rw [typedChoices_iff]
  simp only [mem_singleton]
  constructor
  · intro h
    have hc : S.card = Fintype.card (Fin 13) := by simpa using h.1
    exact eq_of_subset_of_card_le (show S ⊆ (univ : Sig) from subset_univ S) (by rw [card_univ,hc])
  · intro hs
    subst S
    refine ⟨by decide,?_⟩
    intro L hL
    rw [inter_univ]
    exact card_pos.mp (by rw [plane_lines_size L hL]; decide)
theorem choices9_count : (typedChoices 9).card = 1 := by rw [choices9_eq,card_singleton]
#print axioms choices9_eq
#print axioms choices9_count
end DotLean001
