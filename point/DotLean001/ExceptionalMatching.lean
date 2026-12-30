import DotLean001.OccurrenceMatching
open Finset
open scoped BigOperators
namespace DotLean001
variable {α : Type*} [DecidableEq α]

theorem reduced_occurrence_degree (M : Finset α) (sig : α→Finset PLabel)
    (d : Nat) (hd : 0<d)
    (hdeg : ∀ v : PLabel,(M.filter (fun z => v∈sig z)).card≤d)
    (hC : (univ.filter (fun v : PLabel => (M.filter (fun z => v∈sig z)).card=d)).card≤1) :
    ∃ M'⊆M, M.card-1≤M'.card ∧ ∀ v : PLabel,(M'.filter (fun z => v∈sig z)).card≤d-1 := by
  classical
  by_cases hc : ∃ v : PLabel,(M.filter (fun z => v∈sig z)).card=d
  · obtain ⟨v,hv⟩ := hc
    have hpos : 0<(M.filter (fun z => v∈sig z)).card := by omega
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    have hzM := (mem_filter.mp hz).1
    have hzv := (mem_filter.mp hz).2
    refine ⟨M.erase z,erase_subset _ _,by rw [card_erase_of_mem hzM],?_⟩
    intro u
    by_cases he : (M.filter (fun y => u∈sig y)).card=d
    · have huv : u=v := by
        have hu : u∈univ.filter (fun w : PLabel => (M.filter (fun y => w∈sig y)).card=d) := mem_filter.mpr ⟨mem_univ _,he⟩
        have hv' : v∈univ.filter (fun w : PLabel => (M.filter (fun y => w∈sig y)).card=d) := mem_filter.mpr ⟨mem_univ _,hv⟩
        by_contra hn
        have htwo : ({u,v}:Finset PLabel)⊆univ.filter (fun w : PLabel=> (M.filter (fun y => w∈sig y)).card=d) := by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hu
          · exact hv'
        have ht := card_le_card htwo
        simp [hn] at ht
        omega
      subst u
      have hset : (M.erase z).filter (fun y => v∈sig y) = (M.filter (fun y => v∈sig y)).erase z := by
        ext y
        simp [and_assoc,and_left_comm,and_comm]
      rw [hset,card_erase_of_mem hz,hv]
    · have hf : (M.erase z).filter (fun y => u∈sig y)⊆M.filter (fun y => u∈sig y) := filter_subset_filter _ (erase_subset _ _)
      have hh := card_le_card hf
      have hu := hdeg u
      omega
  · refine ⟨M,Subset.rfl,by omega,?_⟩
    intro v
    have hv := hdeg v
    have hne : (M.filter (fun z => v∈sig z)).card≠d := fun he => hc ⟨v,he⟩
    omega
#print axioms reduced_occurrence_degree
end DotLean001
