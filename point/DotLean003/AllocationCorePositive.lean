import DotLean003.AllocationCore
import DotLean003.AllocationMultiplicity
namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

section
variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]

theorem incidence_sum_on (B : I → Finset P) (A : Finset I) (S : Finset P) :
    (∑ z∈S,load B A z) = ∑ i∈A,((B i∩S).card:ℝ) := by
  unfold load
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he : S.filter (fun z=>z∈B i) = B i∩S := by
    ext z
    simp [and_comm]
  unfold indicator
  rw [←sum_filter,he]
  simp

theorem coreOutside_load (B : I → Finset P) (C : Finset I) (z : P)
    (hz : z∈commonPoints B C) (k r : ℕ)
    (hdegree : (labelSet B {z}).card=k) (hC : C.card=r) :
    load B (univ\C) z = (k:ℝ)-(r:ℝ) := by
  have hsub : C⊆labelSet B {z} := common_label_subset B C (by
    intro p hp
    have he : p=z := mem_singleton.mp hp
    simpa [he] using hz)
  have hceq : ((univ:Finset I)\C).filter (fun i=>z∈B i) = labelSet B {z}\C := by
    ext i
    simp [labelSet,and_comm]
  have hle : r ≤ k := by
    have h := card_le_card hsub
    rwa [hC,hdegree] at h
  simp only [load,indicator,←sum_filter,hceq,card_sdiff hsub,hdegree,hC,
    Nat.cast_sub hle, sum_const,nsmul_eq_mul,mul_one]

/-- A core must have an outside block containing two common points. -/
theorem core_has_outside_double (B : I → Finset P) (C : Finset I) (r k : ℕ)
    (hC : C.card=r) (hdegree : ∀ z∈commonPoints B C,(labelSet B {z}).card=k)
    (hinc : ((commonPoints B C).card:ℝ)*((k:ℝ)-(r:ℝ)) >
      (Fintype.card I:ℝ)-(r:ℝ)) :
    ∃ i∈(univ\C),2≤(B i∩commonPoints B C).card := by
  classical
  let S := commonPoints B C
  let U := (univ:Finset I)\C
  have htotal : ∑ i∈U,((B i∩S).card:ℝ) =
      (S.card:ℝ)*((k:ℝ)-(r:ℝ)) := by
    rw [←incidence_sum_on]
    calc
      _ = ∑ _z∈S,((k:ℝ)-(r:ℝ)) := by
        apply sum_congr rfl
        intro z hz
        exact coreOutside_load B C z hz k r (hdegree z hz) hC
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  apply Classical.byContradiction
  intro hn
  have hbound : ∑ i∈U,((B i∩S).card:ℝ) ≤ ∑ _i∈U,(1:ℝ) := by
    apply sum_le_sum
    intro i hi
    have ht : (B i∩S).card ≤ 1 := by
      by_contra hbad
      exact hn ⟨i,hi,by change 2 ≤ (B i ∩ S).card; omega⟩
    exact_mod_cast ht
  have hcard : (U.card:ℝ) = (Fintype.card I:ℝ)-(r:ℝ) := by
    unfold U
    rw [card_sdiff (subset_univ C), Nat.cast_sub (card_le_card (subset_univ C)),hC]
    simp
  simp only [sum_const,nsmul_eq_mul,mul_one,hcard,htotal] at hbound
  exact (not_le_of_gt hinc) hbound

theorem core_incidence_excess (q : ℝ) :
    ell q*(block q-rad q)=vol q-rad q+1 := by
  unfold vol block rad ell
  ring

/-- Positive pair in the common point set of a core. Only the proved
point-degree and outside-incidence identity are used. -/
theorem core_contains_positive_pair (B : I → Finset P) (C : Finset I) (r k : ℕ)
    (hC : C.card=r) (hdegree : ∀ z∈commonPoints B C,(labelSet B {z}).card=k)
    (hinc : ((commonPoints B C).card:ℝ)*((k:ℝ)-(r:ℝ)) >
      (Fintype.card I:ℝ)-(r:ℝ)) :
    ∃ a b : P, a≠b ∧ a∈commonPoints B C ∧ b∈commonPoints B C ∧
      r < (labelSet B {a,b}).card := by
  obtain ⟨i,hi,hic⟩ := core_has_outside_double B C r k hC hdegree hinc
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1<(B i∩commonPoints B C).card by omega)
  have hS : ({a,b}:Finset P)⊆commonPoints B C := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (mem_inter.mp ha).2
    · exact (mem_inter.mp hb).2
  have hsub : insert i C⊆labelSet B {a,b} := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact mem_filter.mpr ⟨mem_univ _,by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact (mem_inter.mp ha).1
        · exact (mem_inter.mp hb).1⟩
    · exact common_label_subset B C hS hj
  have hc := card_le_card hsub
  rw [card_insert_of_not_mem (mem_sdiff.mp hi).2,hC] at hc
  exact ⟨a,b,hne,(mem_inter.mp ha).2,(mem_inter.mp hb).2,by omega⟩

end
#print axioms core_has_outside_double
#print axioms core_contains_positive_pair
end
end DotLean003.Allocation
