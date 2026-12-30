import DotLean003.FinalAllocationBalance
import DotLean003.AllocationCharges
namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
variable {q : ℕ}

theorem edgeCap_formula (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) :
    edgeCap B p = (2*(r q:ℝ)+(edgeDev B p:ℝ))*Allocation.T (edgeDev B p) := by
  unfold edgeCap Signed.residual Allocation.T
  push_cast
  ring

/-- Finite equality-of-capacities argument. The two actual incoming
charge functions have not been assumed to be optimal: all premises are
precisely the mass conservation and per-recipient bounds proved separately. -/
theorem equality_from_allocations (B : Spectral.Family q) (h : Spectral.Regular q B)
    (j e : Finset (Spectral.Pt q)→ℝ)
    (hAlloc : ∑ p∈tight B,localDeviation B p ≤
      (∑ p∈positive B,j p)+(∑ p∈pairs,e p))
    (hPoint : ∀ p∈positive B,localDeviation B p+j p≤pointCap q*excess B p)
    (hPointStrict : ∀ p∈positive B,r q+2≤(through B p).card →
      localDeviation B p+j p<pointCap q*excess B p)
    (hEdge : ∀ p∈pairs,e p≤edgeCap B p)
    (hEdgeStrict : ∀ p∈pairs,edgeDev B p≠0 → edgeDev B p≠1 → e p<edgeCap B p) :
    (∀ p∈positive B,(through B p).card=r q+1) ∧
    (∀ i j, Spectral.Delta B i j=0 ∨ Spectral.Delta B i j=1) := by
  have hb := unordered_balance B h
  have hpart := pair_partition_actual B h
  rw [←hpart.1,sum_union hpart.2,hpart.1] at hb
  have hp := sum_le_sum hPoint
  rw [sum_add_distrib,←mul_sum] at hp
  have he := sum_le_sum hEdge
  have hP : ∀ p∈positive B,(through B p).card=r q+1 := by
    intro p hp
    have hpos := (mem_filter.mp hp).2
    by_contra hne
    have hgt : r q+2≤(through B p).card := by omega
    have hlt := sum_lt_sum hPoint ⟨p,hp,hPointStrict p hp hgt⟩
    rw [sum_add_distrib,←mul_sum] at hlt
    linarith only [hb,hAlloc,he,hlt]
  have hE : ∀ p∈pairs,edgeDev B p=0 ∨ edgeDev B p=1 := by
    intro p hp'
    by_cases h0 : edgeDev B p=0
    · exact Or.inl h0
    by_cases h1 : edgeDev B p=1
    · exact Or.inr h1
    exfalso
    have hlt := sum_lt_sum hEdge ⟨p,hp',hEdgeStrict p hp' h0 h1⟩
    linarith only [hb,hAlloc,hp,hlt]
  refine ⟨hP,?_⟩
  intro i j
  by_cases hne : i=j
  · left
    simp [Spectral.Delta,hne]
  · have hm : ({i,j}:Finset (Spectral.Pt q))∈pairs := by simp [pairs,hne]
    have hr := hE _ hm
    rw [edgeDev_eq B i j hne] at hr
    rcases hr with hr|hr
    · left
      rw [←Signed.devZ_real,hr]
      norm_num
    · right
      rw [←Signed.devZ_real,hr]
      norm_num

theorem equality_delta_nonnegative (B : Spectral.Family q)
    (h : ∀ i j,Spectral.Delta B i j=0∨Spectral.Delta B i j=1) :
    ∀ i j,0≤Spectral.Delta B i j := by
  intro i j
  rcases h i j with he|he <;> rw [he] <;> norm_num

#print axioms equality_from_allocations
end
end DotLean003.FinalAllocation
