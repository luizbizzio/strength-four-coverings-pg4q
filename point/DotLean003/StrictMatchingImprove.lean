import DotLean003.StrictMatchingSupport
import DotLean003.StrictMatchingBoundary
open Finset
open scoped BigOperators
namespace DotLean003.Strict
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]

theorem load_add_scaled (E : Finset (Finset PLabel)) (w d : Finset PLabel→ℝ)
    (t : ℝ) (v : PLabel) :
    load E (fun A => w A+t*d A) v = load E w v+t*load E d v := by
  unfold load
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro A hA
  by_cases h : v∈A <;> simp [h]

theorem total_add_scaled (E : Finset (Finset PLabel)) (w d : Finset PLabel→ℝ)
    (t : ℝ) : (∑ A∈E,(w A+t*d A))=(∑ A∈E,w A)+t*(∑ A∈E,d A) := by
  rw [sum_add_distrib,←mul_sum]

theorem direction_limiting_constraint (E : Finset (Finset PLabel)) (d : Finset PLabel→ℝ)
    (hne : ∃ A∈E,d A≠0) (hcard : ∀ A∈E,0<A.card) :
    (∃ A∈E, d A<0) ∨ (∃ v : PLabel, 0<load E d v) := by
  classical
  by_cases hh : ∃ A∈E,d A<0
  · exact Or.inl hh
  · right
    push_neg at hh
    obtain ⟨A,hA,hAd⟩ := hne
    have hp : 0<d A := lt_of_le_of_ne (hh A hA) (Ne.symm hAd)
    obtain ⟨v,hv⟩ := card_pos.mp (hcard A hA)
    refine ⟨v,?_⟩
    unfold load
    have hnn : ∀ B∈E,0≤(if v∈B then d B else 0) := by
      intro B hB
      split
      · exact hh B hB
      · exact le_refl _
    have hm := single_le_sum hnn hA
    simp [hv] at hm
    exact lt_of_lt_of_le hp hm

theorem active_score_improves (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (hcard : ∀ A∈E,0<A.card) (hw : ∀ A∈E,0≤w A) (hl : ∀ v,load E w v≤1)
    (hbig : (saturated E w).card < (positiveSupport E w).card) :
    ∃ w' : Finset PLabel→ℝ,
      (∀ A∈E,0≤w' A) ∧ (∀ v,load E w' v≤1) ∧
      (∑ A∈E,w A)≤(∑ A∈E,w' A) ∧ activeScore E w'<activeScore E w := by
  classical
  obtain ⟨d,hdzero,hdnon,hdload,hdtotal⟩ := active_kernel_direction E w hbig
  let slack : Sum {A // A∈E} PLabel → ℝ := Sum.elim (fun A => w A.1) (fun v => 1-load E w v)
  let slope : Sum {A // A∈E} PLabel → ℝ := Sum.elim (fun A => -(d A.1)) (load E d)
  have hs : ∀ i,0≤slack i := by
    intro i
    cases i with
    | inl A => exact hw A.1 A.2
    | inr v => exact sub_nonneg.mpr (hl v)
  have hfix : ∀ i,slack i=0 → slope i=0 := by
    intro i hsl
    cases i with
    | inl A =>
      change w A.1=0 at hsl
      have hn : A.1∉positiveSupport E w := by simp [positiveSupport,hsl]
      change -d A.1=0
      simp [hdzero _ hn]
    | inr v =>
      change 1-load E w v=0 at hsl
      exact hdload v (by linarith)
  have hex : ∃ i,0<slope i := by
    rcases direction_limiting_constraint E d hdnon hcard with ⟨A,hA,hneg⟩ | ⟨v,hv⟩
    · exact ⟨Sum.inl ⟨A,hA⟩,neg_pos.mpr hneg⟩
    · exact ⟨Sum.inr v,hv⟩
  obtain ⟨t,ht,hnon,hkeep,ik,ikpos,ikzero⟩ := first_boundary_step slack slope hs hfix hex
  let w' := fun A => w A+t*d A
  have hw' : ∀ A∈E,0≤w' A := by
    intro A hA
    have hh := hnon (Sum.inl ⟨A,hA⟩)
    change 0≤w A-t*(-d A) at hh
    dsimp [w']
    linarith
  have hl' : ∀ v,load E w' v≤1 := by
    intro v
    have hh := hnon (Sum.inr v)
    change 0≤1-load E w v-t*load E d v at hh
    change load E (fun A=>w A+t*d A) v≤1
    rw [load_add_scaled]
    linarith
  have hkeepW (A : Finset PLabel) (hA : A∈E) (hz : w A=0) : w' A=0 := by
    have hh := hkeep (Sum.inl ⟨A,hA⟩) hz
    change w A-t*(-d A)=0 at hh
    dsimp [w']
    linarith
  have hkeepL (v : PLabel) (hv : load E w v=1) : load E w' v=1 := by
    have hh := hkeep (Sum.inr v) (show 1-load E w v=0 by linarith)
    change 1-load E w v-t*load E d v=0 at hh
    change load E (fun A=>w A+t*d A) v=1
    rw [load_add_scaled]
    linarith
  have hsubW : positiveSupport E w' ⊆ positiveSupport E w := by
    intro A hA
    obtain ⟨hAE,hpos⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hAE,?_⟩
    by_contra! hn
    have hz : w A=0 := le_antisymm hn (hw A hAE)
    have hh := hkeepW A hAE hz
    linarith
  let N := univ.filter (fun v : PLabel => load E w v≠1)
  let N' := univ.filter (fun v : PLabel => load E w' v≠1)
  have hsubN : N'⊆N := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro h1
    exact (mem_filter.mp hv).2 (hkeepL v h1)
  have hcw := card_le_card hsubW
  have hcn := card_le_card hsubN
  have hlt : activeScore E w'<activeScore E w := by
    unfold activeScore
    change (positiveSupport E w').card+N'.card < (positiveSupport E w).card+N.card
    cases ik with
    | inl A =>
      change 0<w A.1 at ikpos
      change w A.1-t*(-d A.1)=0 at ikzero
      have hz : w' A.1=0 := by dsimp [w']; linarith
      have hx : A.1∈positiveSupport E w := mem_filter.mpr ⟨A.2,ikpos⟩
      have hn : A.1∉positiveSupport E w' := by simp [positiveSupport,hz]
      have hstrict : positiveSupport E w' ⊂ positiveSupport E w := Finset.ssubset_iff_subset_ne.mpr ⟨hsubW,fun he => hn (he.symm ▸ hx)⟩
      have hc := card_lt_card hstrict
      omega
    | inr v =>
      change 0<1-load E w v at ikpos
      change 1-load E w v-t*load E d v=0 at ikzero
      have hz : load E w' v=1 := by change load E (fun A=>w A+t*d A) v=1; rw [load_add_scaled]; linarith
      have hx : v∈N := mem_filter.mpr ⟨mem_univ _,by linarith⟩
      have hn : v∉N' := by simp [N',hz]
      have hstrict : N'⊂N := Finset.ssubset_iff_subset_ne.mpr ⟨hsubN,fun he=>hn (he.symm ▸ hx)⟩
      have hc := card_lt_card hstrict
      omega
  refine ⟨w',hw',hl',?_,hlt⟩
  change (∑ A∈E,w A)≤∑ A∈E,(w A+t*d A)
  rw [total_add_scaled]
  linarith [mul_nonneg (le_of_lt ht) hdtotal]
#print axioms active_score_improves
end DotLean003.Strict
