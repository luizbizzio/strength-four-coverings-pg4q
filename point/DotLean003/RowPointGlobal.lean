import DotLean003.UnifiedPointGlobal
import DotLean003.RowFinalCounting
namespace DotLean003.RowPointGlobal
open Finset DotLean002 FinalAllocation UnifiedPointGlobal
open scoped BigOperators
noncomputable section
variable {q : ℕ}
/-- Final contradiction uses the independently proved point-only mass, retained
point capacities and the row-based terminal core count after deriving equality. -/
theorem no_strength4_square_cover_row (hq : 4≤q) (B : Spectral.Family q)
    (hc : Covers (v q) (k q) 4 (v q) B) : False := by
  let h:=square_regular hq B hc
  let R:=pointPlan hq B h hc
  have hCap:=actual_point_capacity hq B h hc R
  obtain ⟨hP,hD⟩:=equality_point_only B h (pointIncoming B R)
    (point_only_mass B h R (pointPlan_allowed hq B h hc)) hCap.1 hCap.2
  have hu : RowFinalCounting.UnitPointExcess B := by
    apply RowFinalCounting.unit_from_pair_card B
    intro x y hxy
    have hp : ({x,y}:Finset (Spectral.Pt q))∈pairs:=by simp [pairs,hxy]
    have hmin:=h.pairMin x y hxy
    by_cases ht:(through B {x,y}).card=r q
    · exact Or.inl ht
    · exact Or.inr (hP _ (mem_filter.mpr ⟨hp,by omega⟩))
  have hn : ∀ i j,0≤Spectral.Delta B i j:=by
    intro i j;rcases hD i j with he|he <;> rw [he] <;> norm_num
  exact RowFinalCounting.no_equality_cover hq B hc hn hu

theorem C_strength4_lower_row (q : ℕ) (hq : 4≤q) :
    q*k q+1 ≤ coveringNumber (q*k q) (k q) 4 :=
  lower_from_no_diagonal (by omega : 3≤q) (no_strength4_square_cover_row hq)

theorem C_strength4_lower_expanded_row (q : ℕ) (hq : 4 ≤ q) :
    q^4+q^3+q^2+q+1 ≤ coveringNumber (q^4+q^3+q^2+q) (q^3+q^2+q+1) 4 := by
  have h := C_strength4_lower_row q hq
  change v q+1 ≤ coveringNumber (v q) (k q) 4 at h
  simpa only [v_expansion,k_expansion] using h
#print axioms no_strength4_square_cover_row
#print axioms C_strength4_lower_row
#print axioms C_strength4_lower_expanded_row
end
end DotLean003.RowPointGlobal
