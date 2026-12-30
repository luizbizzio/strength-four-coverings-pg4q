import DotLean001.FractionalConstruction
open Finset
open scoped BigOperators
namespace DotLean001
variable {α : Type*} [DecidableEq α]

def occurrenceCount (M : Finset α) (sig : α→Finset PLabel) (A : Finset PLabel) : Nat :=
  (M.filter (fun z => sig z=A)).card

theorem partition_occurrence_count (M : Finset α) (sig : α→Finset PLabel) :
    (∑ A∈M.image sig,occurrenceCount M sig A)=M.card := by
  have he : (M.image sig).biUnion (fun A => M.filter (fun z => sig z=A))=M := by
    ext z
    constructor
    · intro hz
      obtain ⟨A,hA,hzA⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp hzA).1
    · intro hz
      exact mem_biUnion.mpr ⟨sig z,mem_image_of_mem _ hz,mem_filter.mpr ⟨hz,rfl⟩⟩
  have hd : (↑(M.image sig) : Set (Finset PLabel)).PairwiseDisjoint
      (fun A => M.filter (fun z => sig z=A)) := by
    intro A hA B hB hab
    simp only [Function.onFun,disjoint_left]
    intro z hzA hzB
    exact hab ((mem_filter.mp hzA).2.symm.trans (mem_filter.mp hzB).2)
  have hh := congrArg Finset.card he
  rw [card_biUnion hd] at hh
  exact hh

theorem partition_occurrence_degree (M : Finset α) (sig : α→Finset PLabel) (v : PLabel) :
    (∑ A∈M.image sig,if v∈A then occurrenceCount M sig A else 0)=
      (M.filter (fun z => v∈sig z)).card := by
  let U := M.filter (fun z => v∈sig z)
  have he : (M.image sig).filter (fun A => v∈A)=U.image sig := by
    ext A
    simp only [mem_filter,mem_image,U]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hv⟩
      exact ⟨z,⟨hz,hv⟩,rfl⟩
    · rintro ⟨z,⟨hz,hv⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,hv⟩
  rw [←sum_filter,he]
  have hterm (A : Finset PLabel) (ha : A∈U.image sig) :
      occurrenceCount M sig A=occurrenceCount U sig A := by
    have hv : v∈A := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hz).2
    unfold occurrenceCount
    congr 1
    ext z
    simp only [U,mem_filter]
    constructor
    · rintro ⟨hz,hzA⟩
      exact ⟨⟨hz,hzA.symm ▸ hv⟩,hzA⟩
    · rintro ⟨⟨hz,_⟩,hzA⟩
      exact ⟨hz,hzA⟩
  rw [sum_congr rfl hterm,partition_occurrence_count]
  
theorem fractional_matching_from_occurrences (M : Finset α) (sig : α→Finset PLabel)
    (d : Nat) (hd : 0<d) (hdeg : ∀ v : PLabel,(M.filter (fun z => v∈sig z)).card≤d)
    (hcount : 3*d<M.card) :
    ∃ w : Finset PLabel→ℝ, (∀ A∈M.image sig,0≤w A) ∧
      (∀ v,load (M.image sig) w v≤1) ∧ 3<∑ A∈M.image sig,w A := by
  apply occurrence_fractional_matching (M.image sig) (occurrenceCount M sig) d hd
  · intro v
    rw [partition_occurrence_degree]
    exact hdeg v
  · rw [partition_occurrence_count]
    exact hcount
#print axioms fractional_matching_from_occurrences
end DotLean001
