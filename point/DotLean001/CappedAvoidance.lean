import DotLean001.OccurrenceMatching
open Finset
open scoped BigOperators
namespace DotLean001
variable {α : Type*} [DecidableEq α]

theorem occurrence_avoids_capped (M : Finset α) (sig : α→Finset PLabel)
    (C : Finset PLabel) (d : Nat)
    (hC : C.card≤2) (hdeg : ∀ v∈C,(M.filter (fun z => v∈sig z)).card≤d)
    (hn : 2*d<M.card) :
    ∃ z∈M,∀ v∈sig z,v∉C := by
  let U := C.biUnion (fun v => M.filter (fun z => v∈sig z))
  have hU : U.card≤2*d := by
    calc
      U.card≤ ∑ v∈C,(M.filter (fun z => v∈sig z)).card := card_biUnion_le
      _ ≤ ∑ _v∈C,d := sum_le_sum hdeg
      _ = C.card*d := by simp
      _ ≤ 2*d := Nat.mul_le_mul_right d hC
  have hnot : ¬M⊆U := fun hm => by have hh:=card_le_card hm; omega
  have hmem : ∃ z∈M,z∉U := by
    by_contra! he
    exact hnot he
  obtain ⟨z,hz,hzu⟩ := hmem
  refine ⟨z,hz,?_⟩
  intro v hv hvc
  exact hzu (mem_biUnion.mpr ⟨v,hvc,mem_filter.mpr ⟨hz,hv⟩⟩)

theorem integer_degree_slack (n d : Nat) (hd : 0<d) (hn : n<d) :
    (n:ℝ)/d+1/(d:ℝ)≤1 := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  rw [←add_div]
  apply (div_le_iff₀ hdR).mpr
  have hr : (n:ℝ)+1≤d := by exact_mod_cast (by omega : n+1≤d)
  simpa using hr
#print axioms occurrence_avoids_capped
#print axioms integer_degree_slack
end DotLean001
