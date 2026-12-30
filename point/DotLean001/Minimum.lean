import DotLean001.Counting
namespace DotLean001
open Finset

def Covers (v k t b : ℕ) (B : Fin b → Finset (Fin v)) : Prop :=
  (∀ i, (B i).card=k) ∧ (∀ S : Finset (Fin v), S.card=t → ∃ i, S ⊆ B i)

noncomputable def coveringNumber (v k t : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ B : Fin b → Finset (Fin v), Covers v k t b B}

theorem exact120_iff_lower_upper (h : Exact120) : coveringNumber 120 40 4=121 := by
  obtain ⟨⟨B,hB⟩,hl⟩ := h
  have hmem : 121 ∈ {b : ℕ | ∃ B : Fin b → Finset (Fin 120), Covers 120 40 4 b B} := ⟨B,hB⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hm : coveringNumber 120 40 4 ∈ {b : ℕ | ∃ B : Fin b → Finset (Fin 120), Covers 120 40 4 b B} := Nat.sInf_mem ⟨121,hmem⟩
    obtain ⟨C,hC⟩ := hm
    exact hl _ C hC

#print axioms exact120_iff_lower_upper
end DotLean001
