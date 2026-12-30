import DotLean003.FinalAllocationCrossRoutes
import DotLean003.AllocationCoreShares
namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
variable {q : ℕ}

def pointOut (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (R : Route B p) (u : Finset (Spectral.Pt q)) : ℝ :=
  match R with
  | .core _ =>
      if u∈Allocation.positivePairs B (through B p) (r q) then
        localDeviation B p / ((Allocation.positivePairs B (through B p) (r q)).card:ℝ)
      else 0
  | .transfer s x y _ _ _ _ _ =>
      if u={x,s.w} ∨ u={y,s.w} then localDeviation B p/2 else 0
  | .cross _ _ _ _ _ _ _ => 0

def edgeOut (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (R : Route B p) (u : Finset (Spectral.Pt q)) : ℝ :=
  match R with
  | .core _ => 0
  | .transfer _ _ _ _ _ _ _ _ => 0
  | .cross s x _ _ _ _ _ =>
      Allocation.allocation (crossEdges B p s x)
        (fun e=>Allocation.positiveWeight (edgeDev B e)) (localDeviation B p) u

def Plan (B : Spectral.Family q) := (p : ↥(sources B)) → Route B p.val

def pointIncoming (B : Spectral.Family q) (R : Plan B)
    (u : Finset (Spectral.Pt q)) : ℝ :=
  ∑ p∈(sources B).attach,pointOut B p.val (R p) u

def edgeIncoming (B : Spectral.Family q) (R : Plan B)
    (u : Finset (Spectral.Pt q)) : ℝ :=
  ∑ p∈(sources B).attach,edgeOut B p.val (R p) u

theorem core_positive_subset (B : Spectral.Family q) (C : Finset (Spectral.Pt q)) :
    Allocation.positivePairs B C (r q)⊆positive B := by
  intro u hu
  obtain ⟨hu,hu2⟩ := mem_filter.mp hu
  have hc := (mem_powersetCard.mp hu).2
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hu2⟩

theorem source_core_nonempty (B : Spectral.Family q) (h : Spectral.Regular q B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B)
    (hC : (Allocation.commonPoints B (through B p)).card=q+1) :
    0<(Allocation.positivePairs B (through B p) (r q)).card := by
  have ht := (sources_data B p hp).2.1
  apply Allocation.positive_pairs_nonempty B (through B p) (r q) (k q) ht
  · exact fun z _=>h.degree z
  · rw [hC]
    simp only [Spectral.Pt,Fintype.card_fin]
    unfold v k r
    push_cast
    nlinarith

theorem transfer_recipients (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x y : Spectral.Pt q) (hxy : x≠y) (he : p={x,y})
    (hx : r q<(through B ({x,s.w}:Finset (Spectral.Pt q))).card)
    (hy : r q<(through B ({y,s.w}:Finset (Spectral.Pt q))).card) :
    ({x,s.w}:Finset (Spectral.Pt q))∈positive B ∧
    ({y,s.w}:Finset (Spectral.Pt q))∈positive B ∧
    ({x,s.w}:Finset (Spectral.Pt q))≠({y,s.w}:Finset (Spectral.Pt q)) := by
  have hn : s.w∉p := (mem_sdiff.mp (s.outside s.selected)).2
  have hxw : x≠s.w := fun h=>hn (by simp [he,←h])
  have hyw : y≠s.w := fun h=>hn (by simp [he,←h])
  refine ⟨mem_filter.mpr ⟨by simp [pairs,hxw],hx⟩,
    mem_filter.mpr ⟨by simp [pairs,hyw],hy⟩,?_⟩
  intro hh
  have hz : x∈({y,s.w}:Finset (Spectral.Pt q)) := by rw [←hh]; simp
  simp only [mem_insert,mem_singleton] at hz
  exact hz.elim hxy hxw

/-- The actual selected route always sends the full source amount; a
source is neither dropped nor reused. -/
theorem route_mass (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B) (R : Route B p) :
    (∑ u∈positive B,pointOut B p R u)+(∑ e∈pairs,edgeOut B p R e)=localDeviation B p := by
  classical
  cases R with
  | core hc =>
    let P := Allocation.positivePairs B (through B p) (r q)
    have hpC := source_core_nonempty B h p hp hc
    have hPpos : (0:ℝ)<P.card := by exact_mod_cast hpC
    have hs : (positive B).filter (fun u=>u∈P) = P := by
      ext u
      simp only [mem_filter]
      exact ⟨fun hu=>hu.2,fun hu=>⟨core_positive_subset B _ hu,hu⟩⟩
    simp only [pointOut,edgeOut,sum_const_zero,add_zero]
    change (∑ u∈positive B,if u∈P then localDeviation B p/(P.card:ℝ) else 0)=_
    rw [←sum_filter,hs]
    simp only [sum_const,nsmul_eq_mul]
    field_simp [ne_of_gt hPpos]
    <;> ring
  | transfer s x y hxy he hnc hx hy =>
    obtain ⟨hxP,hyP,hne⟩ := transfer_recipients B p s x y hxy he hx hy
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
    simp only [pointOut,edgeOut,sum_const_zero,add_zero]
    rw [←sum_filter,hs]
    simp [hne,nsmul_eq_mul] <;> ring
  | cross s x y hxy he hnc htx =>
    have htype := cross_route_type hq B h cover p hp s x y hxy he htx
    have hm := Allocation.edge_allocation_mass_for_source (q:ℝ) (localDeviation B p)
      (crossEdges B p s x) (edgeDev B) htype
    have hs : (∑ u∈crossEdges B p s x,Allocation.allocation (crossEdges B p s x)
        (fun e=>Allocation.positiveWeight (edgeDev B e)) (localDeviation B p) u) =
      ∑ u∈pairs,Allocation.allocation (crossEdges B p s x)
        (fun e=>Allocation.positiveWeight (edgeDev B e)) (localDeviation B p) u :=
      sum_subset (cross_edges_pairs B p s x) (fun u _ hn=>by simp [Allocation.allocation,hn])
    simp only [pointOut,edgeOut,sum_const_zero,zero_add]
    rw [←hs,hm]

theorem source_sum_bounds_tight (B : Spectral.Family q) :
    (∑ p∈tight B,localDeviation B p)≤∑ p∈sources B,localDeviation B p := by
  have hs := sum_sdiff (f:=localDeviation B) (show sources B⊆tight B from filter_subset _ _)
  have hz : ∑ p∈tight B\sources B,localDeviation B p≤0 := by
    apply sum_nonpos
    intro p hp
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    by_contra! hpos
    exact hn (mem_filter.mpr ⟨ht,hpos⟩)
  linarith

/-- Global mass conservation for the single deterministic source-routing
plan. This constructs the hAlloc premise from the actual covering and
drops only nonpositive tight-source contributions. -/
theorem actual_allocation_mass (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B) (R : Plan B) :
    ∑ p∈tight B,localDeviation B p ≤
      (∑ u∈positive B,pointIncoming B R u)+(∑ e∈pairs,edgeIncoming B R e) := by
  calc
    _ ≤ ∑ p∈sources B,localDeviation B p := source_sum_bounds_tight B
    _ = ∑ p∈(sources B).attach,localDeviation B p.val := by rw [sum_attach]
    _ = ∑ p∈(sources B).attach,
      ((∑ u∈positive B,pointOut B p.val (R p) u)+(∑ e∈pairs,edgeOut B p.val (R p) e)) := by
        apply sum_congr rfl
        intro p hp
        exact (route_mass hq B h cover p.val p.property (R p)).symm
    _ = _ := by
      unfold pointIncoming edgeIncoming
      rw [sum_add_distrib]
      congr 1 <;> rw [sum_comm]

#print axioms route_mass
#print axioms actual_allocation_mass
end
end DotLean003.FinalAllocation
