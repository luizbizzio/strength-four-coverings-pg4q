import DotLean003.StrictMatchingPlane
open Finset
open scoped BigOperators
namespace DotLean003.Strict
set_option autoImplicit false
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]

-- Repeated four-signatures count with multiplicity. The construction
-- is a fractional matching on distinct signatures, with weight c(A)/d.
theorem occurrence_fractional_matching
    (q : ℕ) (E : Finset (Finset PLabel)) (c : Finset PLabel→Nat) (d : Nat)
    (hd : 0<d) (hdeg : ∀ v : PLabel,(∑ A∈E,if v∈A then c A else 0)≤d)
    (hc : q*d<∑ A∈E,c A) :
    ∃ w : Finset PLabel→ℝ, (∀ A∈E,0≤w A) ∧ (∀ v,load E w v≤1) ∧
      (q:ℝ)<∑ A∈E,w A := by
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
  
theorem fractional_matching_from_occurrences (q : ℕ) (M : Finset α) (sig : α→Finset PLabel)
    (d : Nat) (hd : 0<d) (hdeg : ∀ v : PLabel,(M.filter (fun z => v∈sig z)).card≤d)
    (hcount : q*d<M.card) :
    ∃ w : Finset PLabel→ℝ, (∀ A∈M.image sig,0≤w A) ∧
      (∀ v,load (M.image sig) w v≤1) ∧ (q:ℝ)<∑ A∈M.image sig,w A := by
  apply occurrence_fractional_matching q (M.image sig) (occurrenceCount M sig) d hd
  · intro v
    rw [partition_occurrence_degree]
    exact hdeg v
  · rw [partition_occurrence_count]
    exact hcount

theorem fractional_matching_extend (q : ℕ) (E F : Finset (Finset PLabel)) (hsub : F⊆E)
    (hF : ∃ w : Finset PLabel→ℝ, (∀ A∈F,0≤w A) ∧
      (∀ v,load F w v≤1) ∧ (q:ℝ)<∑ A∈F,w A) :
    ∃ w : Finset PLabel→ℝ, (∀ A∈E,0≤w A) ∧
      (∀ v,load E w v≤1) ∧ (q:ℝ)<∑ A∈E,w A := by
  classical
  obtain ⟨w,hn,hl,hW⟩ := hF
  let w' := fun A => if A∈F then w A else 0
  have hf : E.filter (fun A => A∈F)=F := by
    ext A
    simp only [mem_filter]
    exact ⟨And.right,fun ha => ⟨hsub ha,ha⟩⟩
  refine ⟨w',?_,?_,?_⟩
  · intro A _
    by_cases ha : A∈F
    · simp [w',ha,hn A ha]
    · simp [w',ha]
  · intro v
    have he : load E w' v=load F w v := by
      unfold load w'
      have hh (A : Finset PLabel) :
          (if v∈A then (if A∈F then w A else 0) else 0)=
          (if A∈F then (if v∈A then w A else 0) else 0) := by
        by_cases hv : v∈A <;> by_cases ha : A∈F <;> simp [hv,ha]
      simp_rw [hh]
      rw [←sum_filter,hf]
    rw [he]
    exact hl v
  · dsimp [w']
    rw [←sum_filter,hf]
    exact hW


#print axioms fractional_matching_from_occurrences
#print axioms fractional_matching_extend
end DotLean003.Strict
