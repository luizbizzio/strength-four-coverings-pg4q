import DotLean003.SignedCounting
import DotLean003.AllocationCore
namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]
def pairs : Finset (Finset α) := (univ : Finset α).powersetCard 2

theorem pair_of_ordered_mem (P : Finset α) (hc : P.card=2)
    (p : α×α) (hp : p∈Signed.orderedPairs P) : ({p.1,p.2}:Finset α)=P := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy,hne⟩ := (Signed.ordered_pair_mem P x y).mp hp
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  · simp [hc,hne]

theorem pair_partition :
    ((pairs : Finset (Finset α)).biUnion Signed.orderedPairs =
      Signed.orderedPairs (univ : Finset α)) ∧
    (↑(pairs : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint Signed.orderedPairs := by
  classical
  constructor
  · ext p
    rcases p with ⟨x,y⟩
    simp only [mem_biUnion]
    constructor
    · rintro ⟨P,hP,hp⟩
      exact (Signed.ordered_pair_mem _ _ _).2
        ⟨mem_univ _,mem_univ _,((Signed.ordered_pair_mem P x y).mp hp).2.2⟩
    · intro hp
      have hne := ((Signed.ordered_pair_mem (univ : Finset α) x y).mp hp).2.2
      exact ⟨{x,y},by simp [pairs,hne],by simp [Signed.ordered_pair_mem,hne]⟩
  · intro P hP R hR hne
    simp only [Function.onFun,disjoint_left]
    intro p hp hr
    have hc : P.card=2 := (mem_powersetCard.mp hP).2
    have hd : R.card=2 := (mem_powersetCard.mp hR).2
    exact hne ((pair_of_ordered_mem P hc p hp).symm.trans (pair_of_ordered_mem R hd p hr))

theorem ordered_symmetric_sum (g : Finset α→ℝ) :
    (∑ p∈Signed.orderedPairs (univ : Finset α),g {p.1,p.2}) =
      2*(∑ P∈(pairs : Finset (Finset α)),g P) := by
  classical
  rw [←pair_partition.1,sum_biUnion pair_partition.2,mul_sum]
  apply sum_congr rfl
  intro P hP
  have hc : P.card=2 := (mem_powersetCard.mp hP).2
  rw [sum_congr rfl (fun p hp=>by rw [pair_of_ordered_mem P hc p hp])]
  simp [Signed.ordered_pairs_card,hc,nsmul_eq_mul]

variable {q : ℕ}
def excess (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) : ℝ :=
  ((through B p).card:ℝ)-(r q:ℝ)
def localDeviation (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) : ℝ :=
  Spectral.d B (through B p)
def pointCap (q : ℕ) : ℝ := (r q:ℝ)*((r q:ℝ)+1)/2
def edgeDev (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) : ℤ :=
  ((Allocation.commonPoints B p).card:ℤ)-(r q:ℤ)
def edgeCap (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) : ℝ :=
  (Signed.residual (r q:ℤ) (edgeDev B p):ℝ)/2
def tight (B : Spectral.Family q) : Finset (Finset (Spectral.Pt q)) :=
  pairs.filter (fun p=>(through B p).card=r q)
def positive (B : Spectral.Family q) : Finset (Finset (Spectral.Pt q)) :=
  pairs.filter (fun p=>r q<(through B p).card)

theorem excess_nonnegative (B : Spectral.Family q) (h : Spectral.Regular q B)
    {p : Finset (Spectral.Pt q)} (hp : p∈pairs) : 0≤excess B p := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
  unfold excess
  have hh : (r q:ℝ)≤((through B ({x,y}:Finset (Spectral.Pt q))).card:ℝ) := by
    exact_mod_cast h.pairMin x y hxy
  linarith

theorem pair_partition_actual (B : Spectral.Family q) (h : Spectral.Regular q B) :
    positive B ∪ tight B = pairs ∧ Disjoint (positive B) (tight B) := by
  constructor
  · ext p
    simp only [positive,tight,mem_union,mem_filter]
    constructor
    · tauto
    · intro hp
      have hm := excess_nonnegative B h hp
      unfold excess at hm
      have hmN : r q≤(through B p).card := by exact_mod_cast (sub_nonneg.mp hm)
      by_cases he : (through B p).card=r q
      · exact Or.inr ⟨hp,he⟩
      · exact Or.inl ⟨hp,by omega⟩
  · apply disjoint_left.mpr
    intro p hp ht
    have hh := (mem_filter.mp hp).2
    have he := (mem_filter.mp ht).2
    omega

theorem common_pair_eq_inter (B : Spectral.Family q) (i j : Spectral.Pt q) :
    Allocation.commonPoints B {i,j}=B i∩B j := by
  classical
  ext x
  simp only [Allocation.commonPoints,mem_filter,mem_univ,true_and,mem_inter]
  constructor
  · intro hx
    exact ⟨hx i (by simp),hx j (by simp)⟩
  · intro hx t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hx.1
    · exact hx.2

theorem edgeDev_eq (B : Spectral.Family q) (i j : Spectral.Pt q) (hne : i≠j) :
    edgeDev B {i,j}=Signed.devZ B (i,j) := by
  simp [edgeDev,common_pair_eq_inter,Signed.devZ,hne]

theorem ordered_filter_eq {β : Type*} [Fintype β] [DecidableEq β] :
    Signed.orderedPairs (univ : Finset β) =
      univ.filter (fun p : β×β=>p.1≠p.2) := by
  ext p
  rcases p with ⟨x,y⟩
  simp [Signed.ordered_pair_mem]

theorem excess_sum (B : Spectral.Family q) (h : Spectral.Regular q B) :
    ∑ p∈pairs,excess B p = (v q:ℝ)*(r q:ℝ)/2 := by
  have hfull : (∑ ij : Spectral.Pt q×Spectral.Pt q,Spectral.Phi B ij.1 ij.2)=
      (v q:ℝ)*(r q:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Spectral.point_excess_row_sum B h]
    simp [Spectral.Pt,nsmul_eq_mul]
  have hord : (∑ p∈Signed.orderedPairs (univ:Finset (Spectral.Pt q)),excess B {p.1,p.2})=
      ∑ ij : Spectral.Pt q×Spectral.Pt q,Spectral.Phi B ij.1 ij.2 := by
    rw [ordered_filter_eq,sum_filter]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases he : i=j <;> simp [Spectral.Phi,excess,he]
  rw [ordered_symmetric_sum,hfull] at hord
  linarith

theorem positive_excess_sum (B : Spectral.Family q) (h : Spectral.Regular q B) :
    ∑ p∈positive B,excess B p = (v q:ℝ)*(r q:ℝ)/2 := by
  have hpart := pair_partition_actual B h
  have ht : (∑ p∈tight B,excess B p)=0 := by
    apply sum_eq_zero
    intro p hp
    unfold excess
    rw [(mem_filter.mp hp).2]
    ring
  have hs := excess_sum B h
  rw [←hpart.1,sum_union hpart.2,ht,add_zero] at hs
  exact hs

theorem residual_sum (B : Spectral.Family q) :
    (∑ ij : Spectral.Pt q×Spectral.Pt q,(Signed.residual (r q:ℤ) (Signed.devZ B ij):ℝ)) =
      4*(∑ p∈pairs,edgeCap B p) := by
  have hs : (∑ ij : Spectral.Pt q×Spectral.Pt q,(Signed.residual (r q:ℤ) (Signed.devZ B ij):ℝ)) =
      ∑ p∈Signed.orderedPairs (univ : Finset (Spectral.Pt q)),
        (Signed.residual (r q:ℤ) (edgeDev B {p.1,p.2}):ℝ) := by
    rw [ordered_filter_eq,sum_filter]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases he : i=j
    · simp [Signed.devZ,he,Signed.residual]
    · simp [edgeDev_eq B i j he,he]
  rw [hs,ordered_symmetric_sum (fun p : Finset (Spectral.Pt q)=>
    (Signed.residual (r q:ℤ) (edgeDev B p):ℝ))]
  unfold edgeCap
  rw [←sum_div]
  ring

/-- Exactly the manuscript's unordered signed identity, with no factor of
two lost between ordered incidence counting and actual edge allocations. -/
theorem unordered_balance (B : Spectral.Family q) (h : Spectral.Regular q B) :
    ∑ p∈pairs,localDeviation B p =
      pointCap q*(∑ p∈positive B,excess B p)+∑ p∈pairs,edgeCap B p := by
  have hs := Signed.signed_link_identity B h
  change (∑ p∈Signed.orderedPairs (univ:Finset (Spectral.Pt q)),2*localDeviation B {p.1,p.2}) = _ at hs
  rw [ordered_symmetric_sum (fun p : Finset (Spectral.Pt q)=>2*localDeviation B p)] at hs
  rw [←mul_sum,residual_sum] at hs
  rw [positive_excess_sum B h]
  unfold pointCap
  nlinarith only [hs]

#print axioms unordered_balance
end
end DotLean003.FinalAllocation
