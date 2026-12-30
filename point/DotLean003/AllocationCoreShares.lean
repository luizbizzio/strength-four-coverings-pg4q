import DotLean003.AllocationCorePositive
import DotLean003.AllocationWitness
namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

section
variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

def positivePairs (B : I→Finset P) (C : Finset I) (r : ℕ) : Finset (Finset P) :=
  ((commonPoints B C).powersetCard 2).filter (fun p=>r<(labelSet B p).card)

def tightPairs (B : I→Finset P) (C : Finset I) (r : ℕ) : Finset (Finset P) :=
  ((commonPoints B C).powersetCard 2).filter (fun p=>(labelSet B p).card=r)

theorem core_pair_partition (B : I→Finset P) (C : Finset I) (r : ℕ)
    (hC : C.card=r) :
    (positivePairs B C r).card+(tightPairs B C r).card =
      Nat.choose (commonPoints B C).card 2 := by
  classical
  have hdisj : Disjoint (positivePairs B C r) (tightPairs B C r) := by
    apply disjoint_left.mpr
    intro p hp ht
    unfold positivePairs at hp
    unfold tightPairs at ht
    have hpos := (mem_filter.mp hp).2
    have hT := (mem_filter.mp ht).2
    omega
  have hun : positivePairs B C r∪tightPairs B C r = (commonPoints B C).powersetCard 2 := by
    ext p
    simp only [mem_union,positivePairs,tightPairs,mem_filter]
    constructor
    · tauto
    · intro hp
      have hs := (mem_powersetCard.mp hp).1
      have hmin := card_le_card (common_label_subset B C hs)
      rw [hC] at hmin
      by_cases ht : (labelSet B p).card=r
      · exact Or.inr ⟨hp,ht⟩
      · exact Or.inl ⟨hp,by omega⟩
  have he := card_union_of_disjoint hdisj
  rw [hun,card_powersetCard] at he
  exact he.symm

theorem tight_pair_recovers (B : I→Finset P) (C : Finset I) (r : ℕ)
    (hC : C.card=r) (p : Finset P) (hp : p∈tightPairs B C r) :
    labelSet B p = C := by
  unfold tightPairs at hp
  have h := mem_filter.mp hp
  exact (tight_in_core_recovers B C p r hC h.2 (mem_powersetCard.mp h.1).1).symm

/-- Each tight pair determines its unique core, even if more than one
tight pair generates that core. -/
theorem tight_pair_unique_core (B : I→Finset P) (C D : Finset I) (r : ℕ)
    (hC : C.card=r) (hD : D.card=r)
    (p : Finset P) (hpC : p∈tightPairs B C r) (hpD : p∈tightPairs B D r) :
    C=D := (tight_pair_recovers B C r hC p hpC).symm.trans
      (tight_pair_recovers B D r hD p hpD)

/-- A core has at least one recipient, as demonstrated by actual incidence. -/
theorem positive_pairs_nonempty (B : I→Finset P) (C : Finset I) (r k : ℕ)
    (hC : C.card=r) (hdegree : ∀ z∈commonPoints B C,(labelSet B {z}).card=k)
    (hinc : ((commonPoints B C).card:ℝ)*((k:ℝ)-(r:ℝ)) >
      (Fintype.card I:ℝ)-(r:ℝ)) :
    0<(positivePairs B C r).card := by
  obtain ⟨a,b,hne,ha,hb,hpos⟩ := core_contains_positive_pair B C r k hC hdegree hinc
  have hsub : ({a,b}:Finset P)⊆commonPoints B C := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  exact card_pos.mpr ⟨{a,b},mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨hsub,by simp [hne]⟩,hpos⟩⟩

/-- The contribution of all tight pairs of this core is exactly their
number times d of the core (the label set, not a source-dependent choice). -/
theorem core_tight_sum (B : I→Finset P) (C : Finset I) (r : ℕ)
    (hC : C.card=r) (d : Finset I→ℝ) :
    ∑ p∈tightPairs B C r,d (labelSet B p) =
      ((tightPairs B C r).card:ℝ)*d C := by
  calc
    _ = ∑ _p∈tightPairs B C r,d C := by
      apply sum_congr rfl
      intro p hp
      rw [tight_pair_recovers B C r hC p hp]
    _ = _ := by simp [nsmul_eq_mul]

def coreCharge (B : I→Finset P) (C : Finset I) (r : ℕ)
    (d : Finset I→ℝ) : ℝ :=
  ((tightPairs B C r).card:ℝ)*d C/((positivePairs B C r).card:ℝ)

/-- Equally sharing a core's full source amount preserves mass. -/
theorem core_charge_preserves (B : I→Finset P) (C : Finset I) (r : ℕ)
    (hC : C.card=r) (d : Finset I→ℝ) (hpos : 0<(positivePairs B C r).card) :
    ∑ p∈tightPairs B C r,d (labelSet B p) =
      ∑ _p∈positivePairs B C r,coreCharge B C r d := by
  have hpR : 0<((positivePairs B C r).card:ℝ) := by exact_mod_cast hpos
  rw [core_tight_sum B C r hC]
  simp only [sum_const,nsmul_eq_mul,coreCharge]
  field_simp [ne_of_gt hpR]
  <;> ring

/-- Exact formula for the line-pair count without trusting floating point. -/
theorem choose_succ_two (q : ℕ) : 2*Nat.choose (q+1) 2=q*(q+1) := by
  induction q with
  | zero => decide
  | succ q ih =>
    change 2*Nat.choose (q+1+1) 2=(q+1)*(q+1+1)
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith

/-- The entire per-positive-pair core contribution is strictly smaller
than r²/2, from equal sharing and the recovered-line bound. -/
theorem core_charge_lt (B : I→Finset P) (C : Finset I) (r q : ℕ)
    (hq : 4≤q) (hC : C.card=r) (hr : (r:ℝ)=rad q)
    (hcommon : (commonPoints B C).card=q+1)
    (d : Finset I→ℝ) (hd0 : 0≤d C) (hd : d C≤(r:ℝ))
    (hpos : 0<(positivePairs B C r).card) :
    coreCharge B C r d < (rad q)^2/2 := by
  have hh := core_pair_partition B C r hC
  rw [hcommon] at hh
  have hchoose := choose_succ_two q
  have hchooseR : 2*(Nat.choose (q+1) 2:ℝ)=(q:ℝ)*((q:ℝ)+1) := by
    exact_mod_cast hchoose
  have heq : ((positivePairs B C r).card:ℝ)+((tightPairs B C r).card:ℝ) =
      (Nat.choose (q+1) 2:ℝ) := by exact_mod_cast hh
  have hm : (Nat.choose (q+1) 2:ℝ)=linePairs q := by
    unfold linePairs ell
    linarith
  rw [hm] at heq
  have hp : 1≤((positivePairs B C r).card:ℝ) := by
    exact_mod_cast (show 1≤(positivePairs B C r).card by omega)
  have ht0 : 0≤((tightPairs B C r).card:ℝ) := by positivity
  have hMp : ((positivePairs B C r).card:ℝ)≤linePairs q := by linarith
  have hTd : ((tightPairs B C r).card:ℝ)=linePairs q-((positivePairs B C r).card:ℝ) := by
    linarith
  rw [hr] at hd
  unfold coreCharge
  rw [hTd]
  have hb := equal_core_share_le hp hMp hd0 hd
  have hqR : (4:ℝ)≤(q:ℝ) := by exact_mod_cast hq
  exact hb.trans_lt (one_core_cost_lt hqR)

end
#print axioms core_pair_partition
#print axioms tight_pair_unique_core
#print axioms core_charge_preserves
#print axioms core_charge_lt
end
end DotLean003.Allocation
