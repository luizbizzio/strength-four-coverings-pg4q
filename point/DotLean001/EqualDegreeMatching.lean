import DotLean001.CappedAvoidance
open Finset
open scoped BigOperators
namespace DotLean001
variable {α : Type*} [DecidableEq α]

theorem fractional_matching_equal_count (M : Finset α) (sig : α→Finset PLabel)
    (d : Nat) (hd : 0<d) (hdeg : ∀ v : PLabel,(M.filter (fun z => v∈sig z)).card≤d)
    (hcount : 3*d=M.card)
    (hcapped : (univ.filter (fun v : PLabel => (M.filter (fun z => v∈sig z)).card=d)).card≤2) :
    ∃ w : Finset PLabel→ℝ, (∀ A∈M.image sig,0≤w A) ∧
      (∀ v,load (M.image sig) w v≤1) ∧ 3<∑ A∈M.image sig,w A := by
  let E := M.image sig
  let w := fun A : Finset PLabel => (occurrenceCount M sig A:ℝ)/d
  let C := univ.filter (fun v : PLabel => (M.filter (fun z => v∈sig z)).card=d)
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hnonneg : ∀ A∈E,0≤w A := by intro A hA; dsimp [w]; positivity
  have hload (v : PLabel) : load E w v=((M.filter (fun z => v∈sig z)).card:ℝ)/d := by
    unfold load w E
    have hterm (A : Finset PLabel) :
      (if v∈A then (occurrenceCount M sig A:ℝ)/d else 0)=
       ((if v∈A then occurrenceCount M sig A else 0):Nat)/(d:ℝ) := by
      split <;> simp
    simp_rw [hterm,←sum_div]
    congr 1
    exact_mod_cast partition_occurrence_degree M sig v
  have hl : ∀ v,load E w v≤1 := by
    intro v
    rw [hload]
    apply (div_le_iff₀ hdR).mpr
    simpa using (show ((M.filter (fun z => v∈sig z)).card:ℝ)≤d by exact_mod_cast hdeg v)
  have hsum : (∑ A∈E,w A)=3 := by
    unfold w E
    rw [←sum_div]
    have hh : (∑ A∈M.image sig,(occurrenceCount M sig A:ℝ))=M.card := by
      exact_mod_cast partition_occurrence_count M sig
    rw [hh,←hcount,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  obtain ⟨z,hz,havoid⟩ := occurrence_avoids_capped M sig C d hcapped
      (fun v _=>hdeg v) (by omega)
  have hA : sig z∈E := mem_image_of_mem _ hz
  have hslack : ∀ v∈sig z,load E w v+1/(d:ℝ)≤1 := by
    intro v hv
    rw [hload]
    have hn : (M.filter (fun z => v∈sig z)).card<d := by
      have hh := havoid v hv
      have he : (M.filter (fun z => v∈sig z)).card≠d := by
        intro he
        exact hh (mem_filter.mpr ⟨mem_univ _,he⟩)
      exact lt_of_le_of_ne (hdeg v) he
    exact integer_degree_slack _ _ hd hn
  obtain ⟨w',hw',hl',hs'⟩ := fractional_increment E w (sig z) hA (1/(d:ℝ))
      (by positivity) hnonneg hl hslack
  refine ⟨w',hw',hl',?_⟩
  rw [hs',hsum]
  have hpos : (0:ℝ)<1/d := by positivity
  linarith
#print axioms fractional_matching_equal_count
end DotLean001
