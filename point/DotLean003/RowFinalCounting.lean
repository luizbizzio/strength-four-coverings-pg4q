import DotLean003.RegularBridge
import DotLean003.RowEqualityCore
import DotLean003.AllocationCorePositive
import DotLean003.AllocationWitness

open Finset
open scoped BigOperators
namespace DotLean003.RowFinalCounting
open DotLean002

variable {q : ℕ}
abbrev Pt (q : ℕ) := Spectral.Pt q
abbrev Family (q : ℕ) := Spectral.Family q

def pairLabel (B : Family q) (p : Pt q × Pt q) : Finset (Pt q) := through B {p.1,p.2}

def allPairs (q : ℕ) : Finset (Pt q × Pt q) :=
  Signed.orderedPairs (univ : Finset (Pt q))

def tightOrdered (B : Family q) : Finset (Pt q × Pt q) :=
  (allPairs q).filter (fun p=>(pairLabel B p).card=r q)

def positiveOrdered (B : Family q) : Finset (Pt q × Pt q) :=
  (allPairs q).filter (fun p=>r q<(pairLabel B p).card)

/-- The exact equality conclusion needed from the charge capacities. -/
def UnitPointExcess (B : Family q) : Prop :=
  ∀ p∈positiveOrdered B,(pairLabel B p).card=r q+1

theorem unit_from_pair_card (B : Family q)
    (he : ∀ x y : Pt q, x≠y →
      (through B {x,y}).card=r q ∨ (through B {x,y}).card=r q+1) :
    UnitPointExcess B := by
  intro p hp
  have hn := ((Signed.ordered_pair_mem (univ : Finset (Pt q)) p.1 p.2).mp
    (mem_filter.mp hp).1).2.2
  have hpos := (mem_filter.mp hp).2
  rcases he p.1 p.2 hn with h|h
  · change r q<(through B {p.1,p.2}).card at hpos
    omega
  · exact h

def cores (B : Family q) : Finset (Finset (Pt q)) :=
  (tightOrdered B).image (pairLabel B)

def corePositive (B : Family q) (C : Finset (Pt q)) : Finset (Pt q × Pt q) :=
  (Signed.orderedPairs (Allocation.commonPoints B C)).filter (fun p=>r q<(pairLabel B p).card)

def coreTight (B : Family q) (C : Finset (Pt q)) : Finset (Pt q × Pt q) :=
  (Signed.orderedPairs (Allocation.commonPoints B C)).filter (fun p=>(pairLabel B p).card=r q)

theorem allPairs_mem (p : Pt q × Pt q) : p∈allPairs q ↔ p.1≠p.2 := by
  rcases p with ⟨x,y⟩
  simp [allPairs,Signed.ordered_pair_mem]

theorem tight_pos_disjoint (B : Family q) : Disjoint (tightOrdered B) (positiveOrdered B) := by
  rw [disjoint_left]
  intro p ht hp
  have h1 := (mem_filter.mp ht).2
  have h2 := (mem_filter.mp hp).2
  omega

theorem tight_pos_union (B : Family q) (h : Spectral.Regular q B) :
    tightOrdered B∪positiveOrdered B=allPairs q := by
  ext p
  simp only [tightOrdered,positiveOrdered,mem_union,mem_filter]
  constructor
  · tauto
  · intro hp
    have hn := (allPairs_mem p).mp hp
    have hm : r q≤(pairLabel B p).card := h.pairMin p.1 p.2 hn
    rcases eq_or_lt_of_le hm with he|he
    · exact Or.inl ⟨hp,he.symm⟩
    · exact Or.inr ⟨hp,he⟩

theorem tight_pos_count_total (B : Family q) (h : Spectral.Regular q B) :
    (tightOrdered B).card+(positiveOrdered B).card=v q*(v q-1) := by
  rw [←card_union_of_disjoint (tight_pos_disjoint B),tight_pos_union B h]
  simp [allPairs,Signed.ordered_pairs_card]

theorem unit_positive_count (B : Family q) (h : Spectral.Regular q B)
    (hu : UnitPointExcess B) : (positiveOrdered B).card=v q*r q := by
  classical
  have hterm (p : Pt q × Pt q) :
      Spectral.Phi B p.1 p.2=(if p∈positiveOrdered B then (1:ℝ) else 0) := by
    by_cases hxy : p.1=p.2
    · have hn : p∉positiveOrdered B := by
        intro hp
        exact ((allPairs_mem p).mp (mem_filter.mp hp).1) hxy
      simp [Spectral.Phi,hxy,hn]
    · by_cases hp : p∈positiveOrdered B
      · have hh := hu p hp
        simp [Spectral.Phi,hxy,hp,pairLabel] at hh ⊢
        rw [hh]
        push_cast
        ring
      · have hmn := h.pairMin p.1 p.2 hxy
        have hh : (pairLabel B p).card=r q := by
          by_contra hn
          apply hp
          exact mem_filter.mpr ⟨(allPairs_mem p).mpr hxy,by
            change r q≤(pairLabel B p).card at hmn
            omega⟩
        have hh' : (through B ({p.1,p.2}:Finset (Pt q))).card=r q := hh
        simp [Spectral.Phi,hxy,hp,hh']
  have hsum : (∑ p : Pt q × Pt q,Spectral.Phi B p.1 p.2)=(v q:ℝ)*(r q:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Spectral.point_excess_row_sum B h]
    simp [nsmul_eq_mul]
  have hc : ((positiveOrdered B).card:ℝ)=(v q:ℝ)*(r q:ℝ) := by
    calc
      _ = ∑ p∈positiveOrdered B,(1:ℝ) := by simp
      _ = ∑ p : Pt q × Pt q,if p∈positiveOrdered B then (1:ℝ) else 0 := by
        rw [←sum_filter]
        simp
      _ = _ := by simp_rw [←hterm]; exact hsum
  exact_mod_cast hc

theorem core_facts (hq : 4≤q) (B : Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (hD : ∀ i j,0≤Spectral.Delta B i j)
    (C : Finset (Pt q)) (hC : C∈cores B) :
    (∃ p∈tightOrdered B,C=pairLabel B p) ∧ C.card=r q ∧
    (Allocation.commonPoints B C).card=q+1 ∧
    (∀ z∉Allocation.commonPoints B C,(C.filter (fun i=>z∈B i)).card≤2*(q+1)-1) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hC
  have hne := (allPairs_mem p).mp (mem_filter.mp hp).1
  have ht : (pairLabel B p).card=r q := (mem_filter.mp hp).2
  have hs : ({p.1,p.2}:Finset (Pt q)).card=2 := by simp [hne]
  obtain ⟨T,_,_,_,_,hCommon,hOutside⟩ :=
    Signed.all_tight_pairs_core_at_equality_row hq B h hc {p.1,p.2} hs ht
      (square_triple_min hq B hc _ hs) hD
  exact ⟨⟨p,hp,rfl⟩,ht,hCommon,hOutside⟩

theorem core_pos_nonempty_twice (hq : 4≤q)
    (B : Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (hD : ∀ i j,0≤Spectral.Delta B i j)
    (C : Finset (Pt q)) (hC : C∈cores B) :
    2≤(corePositive B C).card := by
  obtain ⟨_,hCard,hCommon,_⟩ := core_facts hq B h hc hD C hC
  have hInc : ((Allocation.commonPoints B C).card:ℝ)*((k q:ℝ)-(r q:ℝ)) >
      (Fintype.card (Pt q):ℝ)-(r q:ℝ) := by
    rw [hCommon]
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    have he : ((q:ℝ)+1)*((k q:ℝ)-(r q:ℝ))=(v q:ℝ)-(r q:ℝ)+1 := by
      unfold v k r
      push_cast
      ring
    linarith only [he]
  obtain ⟨a,b,hne,ha,hb,hp⟩ :=
    Allocation.core_contains_positive_pair B C (r q) (k q) hCard
      (fun z _=>h.degree z) hInc
  have hp1 : (a,b)∈corePositive B C := by
    exact mem_filter.mpr ⟨(Signed.ordered_pair_mem _ a b).mpr ⟨ha,hb,hne⟩,hp⟩
  have hp2 : (b,a)∈corePositive B C := by
    have he : pairLabel B (b,a)=pairLabel B (a,b) := by simp [pairLabel,pair_comm]
    exact mem_filter.mpr ⟨(Signed.ordered_pair_mem _ b a).mpr ⟨hb,ha,hne.symm⟩,
      by rw [he]; exact hp⟩
  exact Nat.succ_le_of_lt (one_lt_card.mpr ⟨(a,b),hp1,(b,a),hp2,
    fun he=>hne (congrArg Prod.fst he)⟩)

theorem core_positive_mem_all (B : Family q) (C : Finset (Pt q)) :
    corePositive B C⊆positiveOrdered B := by
  intro p hp
  rcases p with ⟨a,b⟩
  obtain ⟨hab,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(allPairs_mem _).mpr ((Signed.ordered_pair_mem _ a b).mp hab).2.2,he⟩

theorem unit_core_pos_disjoint (hq : 4≤q) (B : Family q)
    (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (hD : ∀ i j,0≤Spectral.Delta B i j) (hu : UnitPointExcess B)
    (C E : Finset (Pt q)) (hC : C∈cores B) (hE : E∈cores B) (hne : C≠E) :
    Disjoint (corePositive B C) (corePositive B E) := by
  rw [disjoint_left]
  intro p hpC hpE
  obtain ⟨⟨p0,hp0,hgen⟩,hCardC,hCommonC,hOutC⟩ := core_facts hq B h hc hD C hC
  obtain ⟨_,hCardE,hCommonE,hOutE⟩ := core_facts hq B h hc hD E hE
  have hOverlap : (C∩E).card≤2*(q+1)-1 :=
    Allocation.distinct_core_overlap B C E {p0.1,p0.2} hgen
      (hCardC.trans hCardE.symm) hne (hCommonC.trans hCommonE.symm) _ hOutE
  rcases p with ⟨a,b⟩
  have hmemC := (Signed.ordered_pair_mem _ a b).mp (mem_filter.mp hpC).1
  have hmemE := (Signed.ordered_pair_mem _ a b).mp (mem_filter.mp hpE).1
  have hsC : ({a,b}:Finset (Pt q))⊆Allocation.commonPoints B C := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hmemC.1
    · exact hmemC.2.1
  have hsE : ({a,b}:Finset (Pt q))⊆Allocation.commonPoints B E := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hmemE.1
    · exact hmemE.2.1
  have huPair := hu (a,b) (core_positive_mem_all B C hpC)
  have hCE := Allocation.two_core_union_excess C E (pairLabel B (a,b)) (r q) 1
    (2*(q+1)-1) hCardC hCardE huPair
    (Allocation.common_label_subset B C hsC)
    (Allocation.common_label_subset B E hsE) hOverlap
  have hmul := Nat.mul_le_mul_left q (show 4≤q from hq)
  unfold r at hCE
  rw [pow_two] at hCE
  omega

theorem core_tight_count (hq : 4≤q) (B : Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (hD : ∀ i j,0≤Spectral.Delta B i j)
    (C : Finset (Pt q)) (hC : C∈cores B) :
    (coreTight B C).card≤q*(q+1)-2 := by
  have hDisj : Disjoint (coreTight B C) (corePositive B C) := by
    rw [disjoint_left]
    intro p ht hp
    have h1 := (mem_filter.mp ht).2
    have h2 := (mem_filter.mp hp).2
    omega
  have hsub : coreTight B C∪corePositive B C⊆Signed.orderedPairs (Allocation.commonPoints B C) :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hbound := card_le_card hsub
  rw [card_union_of_disjoint hDisj,Signed.ordered_pairs_card] at hbound
  obtain ⟨_,_,hCommon,_⟩ := core_facts hq B h hc hD C hC
  rw [hCommon] at hbound
  have hpos := core_pos_nonempty_twice hq B h hc hD C hC
  have he : q+1-1=q := by omega
  rw [he,Nat.mul_comm (q+1) q] at hbound
  omega

theorem tight_biUnion_cores (B : Family q) :
    tightOrdered B=(cores B).biUnion (coreTight B) := by
  ext p
  constructor
  · intro hp
    have hp' := (mem_filter.mp hp).2
    have hne := (allPairs_mem p).mp (mem_filter.mp hp).1
    have hC : pairLabel B p∈cores B := mem_image.mpr ⟨p,hp,rfl⟩
    have hsub : ({p.1,p.2}:Finset (Pt q))⊆Allocation.commonPoints B (pairLabel B p) :=
      Allocation.common_contains_generator B _
    refine mem_biUnion.mpr ⟨pairLabel B p,hC,mem_filter.mpr ⟨?_,hp'⟩⟩
    rcases p with ⟨a,b⟩
    exact (Signed.ordered_pair_mem _ a b).mpr ⟨hsub (by simp),hsub (by simp),hne⟩
  · intro hp
    obtain ⟨C,_,hpC⟩ := mem_biUnion.mp hp
    obtain ⟨hmem,he⟩ := mem_filter.mp hpC
    rcases p with ⟨a,b⟩
    exact mem_filter.mpr ⟨(allPairs_mem _).mpr ((Signed.ordered_pair_mem _ a b).mp hmem).2.2,he⟩

theorem global_tight_count_bound (hq : 4≤q) (B : Family q)
    (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (hD : ∀ i j,0≤Spectral.Delta B i j) :
    (tightOrdered B).card≤(cores B).card*(q*(q+1)-2) := by
  rw [tight_biUnion_cores B]
  calc
    _ ≤ ∑ C∈cores B,(coreTight B C).card := card_biUnion_le
    _ ≤ ∑ C∈cores B,(q*(q+1)-2) := sum_le_sum (fun C hC=>core_tight_count hq B h hc hD C hC)
    _ = _ := by simp

theorem global_core_count_bound (hq : 4≤q) (B : Family q)
    (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (hD : ∀ i j,0≤Spectral.Delta B i j)
    (hu : UnitPointExcess B) :
    2*(cores B).card≤(positiveOrdered B).card := by
  have hsub : (cores B).biUnion (corePositive B)⊆positiveOrdered B := by
    intro p hp
    obtain ⟨C,_,hpC⟩ := mem_biUnion.mp hp
    exact core_positive_mem_all B C hpC
  calc
    _ = ∑ _C∈cores B,(2:ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ C∈cores B,(corePositive B C).card :=
      sum_le_sum (fun C hC=>core_pos_nonempty_twice hq B h hc hD C hC)
    _ = ((cores B).biUnion (corePositive B)).card := by
      rw [card_biUnion]
      intro C hC E hE hne
      exact unit_core_pos_disjoint hq B h hc hD hu C E hC hE hne
    _ ≤ _ := card_le_card hsub

/-- Actual §8 conclusion: the two equality conditions contradict the core
capacity count for every integer q≥4. No geometric premise is assumed. -/
theorem no_equality_cover (hq : 4≤q) (B : Family q)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (hD : ∀ i j,0≤Spectral.Delta B i j)
    (hu : UnitPointExcess B) : False := by
  let h := square_regular hq B hc
  let n := (cores B).card
  let p := (positiveOrdered B).card
  let t := (tightOrdered B).card
  have hT : t≤n*(q*(q+1)-2) := global_tight_count_bound hq B h hc hD
  have hC : 2*n≤p := global_core_count_bound hq B h hc hD hu
  have htot : t+p=v q*(v q-1) := tight_pos_count_total B h
  have hP : p=v q*r q := unit_positive_count B h hu
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hqterm : 2≤q*(q+1) := by
    have h := Nat.mul_le_mul hq (show 5≤q+1 by omega)
    omega
  have htR : (t:ℝ)≤((n*(q*(q+1)-2):ℕ):ℝ) := by exact_mod_cast hT
  push_cast [Nat.cast_sub hqterm] at htR
  have hcR : (2:ℝ)*(n:ℝ)≤(p:ℝ) := by exact_mod_cast hC
  have hmul := mul_le_mul_of_nonneg_right hcR
      (show 0≤(q:ℝ)*((q:ℝ)+1)-2 by
        have hh := mul_le_mul hqR (show (5:ℝ)≤(q:ℝ)+1 by linarith)
          (by norm_num : (0:ℝ)≤5) (by linarith : (0:ℝ)≤q)
        norm_num at hh
        linarith)
  have hTtwo : 2*(t:ℝ)≤(p:ℝ)*((q:ℝ)*((q:ℝ)+1)-2) := by
    nlinarith only [htR,hmul]
  have hv1 : 1≤v q := by have := v_ge_four (by omega : 3≤q); omega
  have htTot : ((t+p:ℕ):ℝ)=((v q*(v q-1):ℕ):ℝ) := by exact_mod_cast htot
  push_cast [Nat.cast_sub hv1] at htTot
  have hpR : (p:ℝ)=(v q:ℝ)*(r q:ℝ) := by exact_mod_cast hP
  have hComb : (v q:ℝ)*(2*((v q:ℝ)-1))≤(v q:ℝ)*((q:ℝ)*((q:ℝ)+1)*(r q:ℝ)) := by
    calc
      _ = 2*((t:ℝ)+(p:ℝ)) := by rw [htTot]; ring
      _ ≤ (p:ℝ)*((q:ℝ)*((q:ℝ)+1)) := by nlinarith only [hTtwo]
      _ = _ := by rw [hpR]; ring
  have hVpos : 0<(v q:ℝ) := by exact_mod_cast (show 0<v q by omega)
  have hRpos : 0<(r q:ℝ) := by exact_mod_cast r_pos q
  have hqgap : 0<(q:ℝ)^2-(q:ℝ) := by
    have h := mul_pos (show 0<(q:ℝ) by linarith) (show 0<(q:ℝ)-1 by linarith)
    nlinarith only [h]
  have hstrict : (q:ℝ)*((q:ℝ)+1)*(r q:ℝ)<2*((v q:ℝ)-1) := by
    have hv : (v q:ℝ)=(q:ℝ)^2*(r q:ℝ)+(q:ℝ) := by unfold v k; push_cast; ring
    have hh := mul_pos hqgap hRpos
    nlinarith only [hqR,hv,hh]
  exact (not_lt_of_ge hComb) (mul_lt_mul_of_pos_left hstrict hVpos)

#print axioms no_equality_cover
end DotLean003.RowFinalCounting
