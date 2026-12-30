import DotLean003.AllocationArithmetic

namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

section Incidence
variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

/-- Label set through a finite set of points. -/
def labelSet (B : I → Finset P) (S : Finset P) : Finset I :=
  univ.filter (fun i => S ⊆ B i)

/-- Points common to a family of labels. -/
def commonPoints (B : I → Finset P) (C : Finset I) : Finset P :=
  univ.filter (fun p => ∀ i ∈ C, p ∈ B i)

theorem labels_mono (B : I → Finset P) {S T : Finset P} (h : S ⊆ T) :
    labelSet B T ⊆ labelSet B S := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hi).2⟩

theorem common_label_subset (B : I → Finset P) (C : Finset I)
    {S : Finset P} (h : S ⊆ commonPoints B C) : C ⊆ labelSet B S := by
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro x hx
  exact (mem_filter.mp (h hx)).2 i hi

theorem common_contains_generator (B : I → Finset P) (p : Finset P) :
    p ⊆ commonPoints B (labelSet B p) := by
  intro x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro i hi
  exact (mem_filter.mp hi).2 hx

/-- A tight pair contained in a core recovers the exact same labels. -/
theorem tight_in_core_recovers (B : I → Finset P) (C : Finset I) (p : Finset P) (r : ℕ)
    (hC : C.card = r) (hp : (labelSet B p).card = r)
    (hsub : p ⊆ commonPoints B C) : C = labelSet B p := by
  exact eq_of_subset_of_card_le (common_label_subset B C hsub) (by omega)

/-- Distinct cores with tight generators must have distinct common point sets. -/
theorem distinct_core_common (B : I → Finset P) (C D : Finset I) (p : Finset P)
    (hC : C = labelSet B p) (hcard : C.card = D.card) (hne : C ≠ D) :
    commonPoints B C ≠ commonPoints B D := by
  intro he
  have hs : p ⊆ commonPoints B C := by
    rw [hC]
    exact common_contains_generator B p
  rw [he] at hs
  have hDC := common_label_subset B D hs
  rw [←hC] at hDC
  have heq : D = C := eq_of_subset_of_card_le hDC (by omega)
  exact hne heq.symm

/-- Witness orientation is exclusive: forward transfer needs a tight ay and
positive by; reverse transfer needs a tight by and positive ay. -/
theorem orientations_exclusive (B : I → Finset P) (a b y : P) (r : ℕ)
    (hf : (labelSet B {a,y}).card = r ∧ r < (labelSet B {b,y}).card)
    (hr : (labelSet B {b,y}).card = r ∧ r < (labelSet B {a,y}).card) :
    False := by omega

/-- The two kinds of point-pair transfer cannot coexist at any witness,
even with an arbitrary deterministic tie-break. -/
theorem point_transfer_witness_unique (B : I → Finset P) (a b : P) (r : ℕ)
    (A R : Finset P)
    (hA : ∀ y∈A, (labelSet B {a,y}).card = r ∧ r < (labelSet B {b,y}).card)
    (hR : ∀ y∈R, (labelSet B {b,y}).card = r ∧ r < (labelSet B {a,y}).card) :
    Disjoint A R := by
  apply disjoint_left.mpr
  intro y hAy hRy
  exact orientations_exclusive B a b y r (hA y hAy) (hR y hRy)

/-- A witness set of distinct points consumes distinct nonnegative
triple-excess terms. The amount is bounded by the actual excess budget. -/
theorem witness_count_budget (U W : Finset P) (g : P → ℕ) (m total : ℕ)
    (hWU : W ⊆ U) (hmin : ∀ y∈W, m ≤ g y)
    (hsum : ∑ y∈U,g y = total) : W.card*m ≤ total := by
  calc
    _ = ∑ _y∈W,m := by simp
    _ ≤ ∑ y∈W,g y := sum_le_sum hmin
    _ ≤ ∑ y∈U,g y := sum_le_sum_of_subset_of_nonneg hWU (by intros; omega)
    _ = _ := hsum

/-- A joint count across all cross-edge source types for one block-pair
orientation: an ordered endpoint pair determines its unordered source. -/
theorem cross_orientation_count (A B : Finset P) (S : Finset (Finset P))
    (x y : Finset P → P)
    (hs : ∀ p∈S, p = {x p,y p})
    (hx : ∀ p∈S, x p ∈ A ∩ B)
    (hy : ∀ p∈S, y p ∈ A \ B) :
    S.card ≤ (A∩B).card*(A\B).card := by
  let f : Finset P → P×P := fun p => (x p, y p)
  have hinj : ∀ p∈S,∀ p'∈S,f p = f p' → p = p' := by
    intro p hp p' hp' he
    have h1 : x p = x p' := congrArg Prod.fst he
    have h2 : y p = y p' := congrArg Prod.snd he
    rw [hs p hp,hs p' hp',h1,h2]
  have hsub : S.image f ⊆ (A∩B).product (A\B) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hx p hp,hy p hp⟩
  have hcount := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcount
  exact hcount.trans_eq (card_product (A∩B) (A\B))

/-- Two cores containing the same recipient use r labels each in its r+f
labels, so overlap at most L forces excess f≥r-L. -/
theorem two_core_union_excess (C D T : Finset I) (r f L : ℕ)
    (hC : C.card = r) (hD : D.card = r) (hT : T.card = r+f)
    (hCT : C ⊆ T) (hDT : D ⊆ T) (hL : (C∩D).card ≤ L) :
    r ≤ f+L := by
  have hU := card_le_card (union_subset hCT hDT)
  have hcount := card_union_add_card_inter C D
  omega

/-- Overlap bound via a point common to one core and outside the other. -/
theorem core_overlap_from_witness (B : I → Finset P) (C D : Finset I)
    (z : P) (hzC : z ∈ commonPoints B C)
    (hout : (D.filter (fun i=>z∈B i)).card ≤ L) :
    (C∩D).card ≤ L := by
  have hsub : C∩D ⊆ D.filter (fun i=>z∈B i) := by
    intro i hi
    obtain ⟨hiC,hiD⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hiD,(mem_filter.mp hzC).2 i hiC⟩
  exact (card_le_card hsub).trans hout

/-- The key count excludes overlap of a core and a noncore source at small
recipient excess, with its selected point omitted at least once. -/
theorem core_excludes_noncore_transfer (B : I → Finset P)
    (C : Finset I) (a b y : P) (r f h L : ℕ)
    (hC : C.card = r)
    (hab : {a,b} ⊆ commonPoints B C)
    (hrecipient : (labelSet B {a,b}).card = r+f)
    (hsource : (labelSet B {a,y}).card = r)
    (htriple : (labelSet B {a,b,y}).card + h = r)
    (hh : 0 < h)
    (houtside : ∀ z ∉ commonPoints B C,
      (C.filter (fun i => z ∈ B i)).card ≤ L)
    (hsep : f+h+L < r) : False := by
  by_cases hy : y ∈ commonPoints B C
  · have hthree : ({a,b,y}:Finset P) ⊆ commonPoints B C := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact hab (by simp)
      · exact hab (by simp)
      · exact hy
    have hc := card_le_card (common_label_subset B C hthree)
    omega
  · let T := labelSet B ({a,b}:Finset P)
    let U := labelSet B ({a,b,y}:Finset P)
    have hCT : C ⊆ T := common_label_subset B C hab
    have hUT : U ⊆ T := labels_mono B (by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz ⊢
      tauto)
    have hsub : C∩U ⊆ C.filter (fun i=>y∈B i) := by
      intro i hi
      obtain ⟨hiC,hiU⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨hiC,(mem_filter.mp hiU).2 (by simp)⟩
    have hi := (card_le_card hsub).trans (houtside y hy)
    have hcount := card_union_add_card_inter C U
    have huc := card_le_card (union_subset hCT hUT)
    change T.card = r+f at hrecipient
    change U.card+h = r at htriple
    omega

end Incidence

#print axioms point_transfer_witness_unique
#print axioms cross_orientation_count
#print axioms core_excludes_noncore_transfer
end
end DotLean003.Allocation
