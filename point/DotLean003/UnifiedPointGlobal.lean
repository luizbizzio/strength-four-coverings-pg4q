/-
Author: James Sealtiel. Lean code prepared with Dot.
Point-only allocation constructed using the strengthened overlap.
Uses the existing point-recipient capacities and final counting only after deriving the signed equality conditions. No block-pair recipients.
-/
import DotLean003.UnifiedOverlapPoint
import DotLean003.FinalPointCapacity
import DotLean003.FinalCounting

namespace DotLean003.UnifiedPointGlobal
open Finset DotLean002 FinalAllocation
open scoped BigOperators
noncomputable section
variable {q : ℕ}

def allowed {B : Spectral.Family q} {p : Finset (Spectral.Pt q)} (R : Route B p) : Prop :=
  match R with
  | .core _ => True
  | .transfer _ _ _ _ _ _ _ _ => True
  | .cross _ _ _ _ _ _ _ => False

theorem point_route_exists (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B) : ∃ R : Route B p,allowed R := by
  by_cases hC : (Allocation.commonPoints B (through B p)).card=q+1
  · exact ⟨Route.core hC,trivial⟩
  obtain ⟨s⟩:=chosen_exists hq B h hc p hp hC
  obtain ⟨x,y,hxy,he⟩:=card_eq_two.mp (sources_data B p hp).1
  subst p
  have H:=UnifiedOverlap.PointAdapter.point_overlap_any hq B h hc x y s.w hxy hp s.toSelected s.selected
    (by rw [s.omission];exact s.positive)
  exact ⟨Route.transfer s x y hxy rfl hC H.1 H.2,trivial⟩

noncomputable def pointPlan (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B) : Plan B :=
  fun p=>Classical.choose (point_route_exists hq B h hc p.val p.property)

theorem pointPlan_allowed (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B) (p : ↥(sources B)) :
    allowed (pointPlan hq B h hc p) :=
  Classical.choose_spec (point_route_exists hq B h hc p.val p.property)

/-- Mass equality is proved directly on the two permitted constructors.
No edge allocation amount, edge-capacity theorem or combined mass is used. -/
theorem direct_point_mass (B : Spectral.Family q) (h : Spectral.Regular q B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B) (R : Route B p) (hr : allowed R) :
    ∑ u∈positive B,pointOut B p R u=localDeviation B p := by
  classical
  cases R with
  | core hc =>
    let P:=Allocation.positivePairs B (through B p) (r q)
    have hpC:=source_core_nonempty B h p hp hc
    have hPpos : (0:ℝ)<P.card:=by exact_mod_cast hpC
    have hs : (positive B).filter (fun u=>u∈P)=P:=by
      ext u; simp only [mem_filter]
      exact ⟨fun hu=>hu.2,fun hu=>⟨core_positive_subset B _ hu,hu⟩⟩
    simp only [pointOut]
    change (∑ u∈positive B,if u∈P then localDeviation B p/(P.card:ℝ) else 0)=_
    rw [←sum_filter,hs]
    simp only [sum_const,nsmul_eq_mul]
    field_simp [ne_of_gt hPpos] <;> ring
  | transfer s x y hxy he hnc hx hy =>
    obtain ⟨hxP,hyP,hne⟩:=transfer_recipients B p s x y hxy he hx hy
    have hs : (positive B).filter
        (fun u=>u=({x,s.w}:Finset (Spectral.Pt q))∨u=({y,s.w}:Finset (Spectral.Pt q))) =
        {{x,s.w},{y,s.w}} := by
      ext u
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · tauto
      · intro hu
        rcases hu with rfl|rfl
        · exact ⟨hxP,Or.inl rfl⟩
        · exact ⟨hyP,Or.inr rfl⟩
    simp only [pointOut]
    rw [←sum_filter,hs]
    simp [hne,nsmul_eq_mul] <;> ring
  | cross s x y hxy he hnc htx => exact False.elim hr

theorem point_only_mass (B : Spectral.Family q) (h : Spectral.Regular q B)
    (R : Plan B) (hr : ∀ p,allowed (R p)) :
    ∑ p∈tight B,localDeviation B p ≤ ∑ u∈positive B,pointIncoming B R u := by
  calc
    _ ≤ ∑ p∈sources B,localDeviation B p := source_sum_bounds_tight B
    _ = ∑ p∈(sources B).attach,localDeviation B p.val := by rw [sum_attach]
    _ = ∑ p∈(sources B).attach,∑ u∈positive B,pointOut B p.val (R p) u := by
      apply sum_congr rfl
      intro p hp
      exact (direct_point_mass B h p.val p.property (R p) (hr p)).symm
    _ = _ := by unfold pointIncoming;rw [sum_comm]

/-- The signed nonnegative remainder remains mathematical slack, never a recipient. -/
theorem remainder_nonneg (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) :
    0≤edgeCap B p := by
  have hr : (0:ℤ)≤r q:=by positivity
  have hz : -(r q:ℤ)≤edgeDev B p:=by
    unfold edgeDev
    have hh : (0:ℤ)≤((Allocation.commonPoints B p).card:ℤ):=by positivity
    omega
  have H:=Signed.residual_nonnegative hr hz
  unfold edgeCap
  exact div_nonneg (by exact_mod_cast H) (by norm_num)

theorem remainder_zero_binary (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (hzero : edgeCap B p=0) : edgeDev B p=0∨edgeDev B p=1 := by
  have hr : (0:ℤ)<r q:=by exact_mod_cast r_pos q
  have hz : -(r q:ℤ)≤edgeDev B p:=by
    unfold edgeDev
    have hh : (0:ℤ)≤((Allocation.commonPoints B p).card:ℤ):=by positivity
    omega
  unfold edgeCap at hzero
  have H : (Signed.residual (r q:ℤ) (edgeDev B p):ℝ)=0:=by linarith
  exact (Signed.residual_eq_zero_iff hr hz).mp (by exact_mod_cast H)

theorem equality_point_only (B : Spectral.Family q) (h : Spectral.Regular q B)
    (j : Finset (Spectral.Pt q)→ℝ)
    (hAlloc : ∑ p∈tight B,localDeviation B p≤∑ p∈positive B,j p)
    (hPoint : ∀ p∈positive B,localDeviation B p+j p≤pointCap q*excess B p)
    (hPointStrict : ∀ p∈positive B,r q+2≤(through B p).card→
      localDeviation B p+j p<pointCap q*excess B p) :
    (∀ p∈positive B,(through B p).card=r q+1) ∧
    (∀ i j,Spectral.Delta B i j=0∨Spectral.Delta B i j=1) := by
  have hb:=unordered_balance B h
  have hpart:=pair_partition_actual B h
  rw [←hpart.1,sum_union hpart.2,hpart.1] at hb
  have hp:=sum_le_sum hPoint
  rw [sum_add_distrib,←mul_sum] at hp
  have hRnon : 0≤∑ p∈pairs,edgeCap B p:=sum_nonneg fun p _=>remainder_nonneg B p
  have hRzero : ∑ p∈pairs,edgeCap B p=0:=by linarith only [hb,hAlloc,hp,hRnon]
  have hP : ∀ p∈positive B,(through B p).card=r q+1 := by
    intro p hp
    have hpos:=(mem_filter.mp hp).2
    by_contra hn
    have hf2:r q+2≤(through B p).card:=by omega
    have hlt:=sum_lt_sum hPoint ⟨p,hp,hPointStrict p hp hf2⟩
    rw [sum_add_distrib,←mul_sum] at hlt
    linarith only [hb,hAlloc,hRnon,hlt]
  refine ⟨hP,?_⟩
  intro i j
  by_cases hne:i=j
  · left;simp [Spectral.Delta,hne]
  have hm : ({i,j}:Finset (Spectral.Pt q))∈pairs:=by simp [pairs,hne]
  have hs := single_le_sum (f:=edgeCap B) (fun p _=>remainder_nonneg B p) hm
  have hR : edgeCap B {i,j}=0 := le_antisymm (hRzero ▸ hs) (remainder_nonneg B _)
  have hr:=remainder_zero_binary B _ hR
  rw [edgeDev_eq B i j hne] at hr
  rcases hr with hr|hr
  · left;rw [←Signed.devZ_real,hr];norm_num
  · right;rw [←Signed.devZ_real,hr];norm_num

/-- Final contradiction uses the independently proved point-only mass, retained
point capacities and the original terminal core count after deriving equality. -/
theorem no_strength4_square_cover_point_only (hq : 4≤q) (B : Spectral.Family q)
    (hc : Covers (v q) (k q) 4 (v q) B) : False := by
  let h:=square_regular hq B hc
  let R:=pointPlan hq B h hc
  have hCap:=actual_point_capacity hq B h hc R
  obtain ⟨hP,hD⟩:=equality_point_only B h (pointIncoming B R)
    (point_only_mass B h R (pointPlan_allowed hq B h hc)) hCap.1 hCap.2
  have hu : FinalCounting.UnitPointExcess B := by
    apply FinalCounting.unit_from_pair_card B
    intro x y hxy
    have hp : ({x,y}:Finset (Spectral.Pt q))∈pairs:=by simp [pairs,hxy]
    have hmin:=h.pairMin x y hxy
    by_cases ht:(through B {x,y}).card=r q
    · exact Or.inl ht
    · exact Or.inr (hP _ (mem_filter.mpr ⟨hp,by omega⟩))
  have hn : ∀ i j,0≤Spectral.Delta B i j:=by
    intro i j;rcases hD i j with he|he <;> rw [he] <;> norm_num
  exact FinalCounting.no_equality_cover hq B hc hn hu

theorem C_strength4_lower_point_only (q : ℕ) (hq : 4≤q) :
    q*k q+1 ≤ coveringNumber (q*k q) (k q) 4 :=
  lower_from_no_diagonal (by omega : 3≤q) (no_strength4_square_cover_point_only hq)

#print axioms point_route_exists
#print axioms pointPlan_allowed
#print axioms direct_point_mass
#print axioms point_only_mass
#print axioms equality_point_only
#print axioms no_strength4_square_cover_point_only
#print axioms C_strength4_lower_point_only
end
end DotLean003.UnifiedPointGlobal
