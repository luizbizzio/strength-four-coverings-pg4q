/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 4 of PROOF.md, the abstract part: a family of pairwise intersecting `(q + 1)`-sets on
`q ^ 2 + q + 1` indices with nearly equal loads is a projective plane.

Change with respect to PROOF.md: instead of a maximal fractional matching we take positive weights
with the same loads on an affinely independent set of lines (Carathéodory's theorem).
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LineDeletion

open Finset

universe u

/-- What we use of a projective plane of order `q` on the index set `I`. -/
structure IsPlane {α : Type*} [DecidableEq α] (q : ℕ) (I : Finset α) (𝓛 : Finset (Finset α)) :
    Prop where
  card : #𝓛 = q ^ 2 + q + 1
  deg : ∀ i ∈ I, #{L ∈ 𝓛 | i ∈ L} = q + 1
  meet : ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, L ≠ M → #(L ∩ M) = 1

/-- Positive weights with the same loads, on at most `#I` different lines. -/
lemma exists_light {α : Type u} {β : Type*} [DecidableEq α] {q : ℕ} {I : Finset α} {Z : Finset β}
    (hZ : Z.Nonempty) {sig : β → Finset α} (hsub : ∀ z ∈ Z, sig z ⊆ I)
    (hcard : ∀ z ∈ Z, #(sig z) = q + 1) :
    ∃ (ι : Type u) (_ : Fintype ι) (L : ι → Finset α) (w : ι → ℚ), Function.Injective L ∧
      (∀ j, ∃ z ∈ Z, sig z = L j) ∧ Fintype.card ι ≤ #I ∧ (∀ j, 0 < w j) ∧
      ∑ j, w j = #Z ∧ ∀ i ∈ I, ∑ j, (if i ∈ L j then w j else 0) = #{u ∈ Z | i ∈ sig u} := by
  classical
  have hZ0 : (0 : ℚ) < #Z := by exact_mod_cast hZ.card_pos
  set ind : Finset α → (I → ℚ) := fun L i => if i.1 ∈ L then 1 else 0 with hind
  have hx : (∑ z ∈ Z, (1 / (#Z : ℚ)) • ind (sig z))
      ∈ convexHull ℚ ((fun z => ind (sig z)) '' (Z : Set β)) := by
    refine (convex_convexHull ℚ _).sum_mem (fun z _ => by positivity) ?_
      fun z hz => subset_convexHull ℚ _ ⟨z, hz, rfl⟩
    rw [sum_const, nsmul_eq_mul]; field_simp
  obtain ⟨ι, hι, p, w, hp, haff, hw, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hL : ∀ j, ∃ z ∈ Z, ind (sig z) = p j := fun j => by
    obtain ⟨z, hz, h⟩ := hp ⟨j, rfl⟩
    exact ⟨z, hz, h⟩
  choose u hu hup using hL
  -- the coordinates of each line sum to `q + 1`
  have hsum : ∀ j, ∑ i, p j i = (q : ℚ) + 1 := by
    intro j
    rw [← hup j]
    simp only [hind]
    rw [sum_coe_sort I (fun i => if i ∈ sig (u j) then (1 : ℚ) else 0), sum_boole,
      filter_mem_eq_inter, inter_eq_right.2 (hsub _ (hu j)), hcard _ (hu j)]
    push_cast; ring
  have hlin : LinearIndependent ℚ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    refine (affineIndependent_iff.1 haff) univ c ?_ hc j (mem_univ j)
    have h1 : ∑ i, (∑ j, c j • p j) i = 0 := by rw [hc]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [sum_comm] at h1
    simp_rw [← mul_sum, hsum, ← sum_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (by positivity)
  refine ⟨ι, hι, fun j => sig (u j), fun j => #Z * w j, ?_, fun j => ⟨u j, hu j, rfl⟩, ?_,
    fun j => mul_pos hZ0 (hw j), ?_, ?_⟩
  · intro j j' h
    apply haff.injective
    rw [← hup j, ← hup j']
    exact congrArg ind h
  · have := hlin.fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  · rw [← mul_sum, hw1, mul_one]
  · intro i hi
    have h1 := congrFun hwx ⟨i, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp_rw [← hup] at h1
    simp only [hind, mul_ite, mul_one, mul_zero] at h1
    have h2 : ∑ j, (if i ∈ sig (u j) then #Z * w j else 0)
        = #Z * ∑ j, (if i ∈ sig (u j) then w j else 0) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [h2, h1, ← sum_filter, sum_const, nsmul_eq_mul]
    field_simp

/-- Section 4 of PROOF.md: the different short signatures are the lines of a projective plane. -/
theorem isPlane_image {α : Type u} {β : Type*} [DecidableEq α] {q : ℕ} {I : Finset α}
    (hI : #I = q ^ 2 + q + 1) {Z : Finset β} (hZ : Z.Nonempty) {sig : β → Finset α}
    (hsub : ∀ z ∈ Z, sig z ⊆ I) (hcard : ∀ z ∈ Z, #(sig z) = q + 1)
    (hmeet : ∀ z ∈ Z, ∀ u ∈ Z, (sig z ∩ sig u).Nonempty) (K : ℚ)
    (hup : ∀ z ∈ Z, ∑ i ∈ sig z, (#{u ∈ Z | i ∈ sig u} : ℚ) ≤ #Z + K)
    (hlow : ∀ i ∈ I, K < #{u ∈ Z | i ∈ sig u}) : IsPlane q I (Z.image sig) := by
  classical
  obtain ⟨ι, _, L, w, hinj, hLZ, hle, hw, hw1, hload⟩ := exists_light hZ hsub hcard
  have hLI : ∀ j, L j ⊆ I := fun j => by
    obtain ⟨z, hz, h⟩ := hLZ j; rw [← h]; exact hsub z hz
  have hLc : ∀ j, #(L j) = q + 1 := fun j => by
    obtain ⟨z, hz, h⟩ := hLZ j; rw [← h]; exact hcard z hz
  have hLm : ∀ j j', 1 ≤ #(L j ∩ L j') := fun j j' => by
    obtain ⟨z, hz, h⟩ := hLZ j; obtain ⟨z', hz', h'⟩ := hLZ j'
    rw [← h, ← h']; exact (hmeet z hz z' hz').card_pos
  -- the weight of each line
  have hwK : ∀ j, q * w j ≤ K := by
    intro j
    obtain ⟨z, hz, h⟩ := hLZ j
    have h1 := hup z hz
    rw [h, ← sum_congr rfl fun i hi => hload i (hLI j hi), sum_comm] at h1
    have h2 : ∀ j', ∑ i ∈ L j, (if i ∈ L j' then w j' else 0) = #(L j ∩ L j') * w j' := by
      intro j'
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
    simp_rw [h2] at h1
    have h3 : ∑ j', (w j' + if j' = j then q * w j else 0) ≤ ∑ j', (#(L j ∩ L j') : ℚ) * w j' := by
      refine sum_le_sum fun j' _ => ?_
      split_ifs with hj
      · rw [hj, inter_self, hLc]; push_cast; linarith
      · have : (1 : ℚ) ≤ #(L j ∩ L j') := by exact_mod_cast hLm j j'
        nlinarith [hw j']
    rw [sum_add_distrib, hw1, sum_ite_eq' univ j, ite_eq_left (mem_univ j)] at h3
    linarith
  -- every index lies on at least `q + 1` lines
  have hdeg : ∀ i ∈ I, q + 1 ≤ #{j | i ∈ L j} := by
    intro i hi
    by_contra! hcon
    have h1 := hlow i hi
    rw [← hload i hi, ← sum_filter] at h1
    have h2 : (q : ℚ) * ∑ j with i ∈ L j, w j ≤ #{j | i ∈ L j} * K := by
      rw [mul_sum, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun j _ => hwK j
    have h3 : (#{j | i ∈ L j} : ℚ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ hcon
    have hj : ∃ j : ι, True := by
      obtain ⟨z, hz⟩ := hZ
      by_contra hne
      have : IsEmpty ι := ⟨fun j => hne ⟨j, trivial⟩⟩
      rw [univ_eq_empty, sum_empty] at hw1
      have : #Z = 0 := by exact_mod_cast hw1.symm
      exact absurd (card_eq_zero.1 this) (ne_empty_of_mem hz)
    obtain ⟨j, -⟩ := hj
    have h4 : (0 : ℚ) ≤ K := le_trans (mul_nonneg (by positivity) (hw j).le) (hwK j)
    have h5 : (#{j | i ∈ L j} : ℚ) * K ≤ q * K := mul_le_mul_of_nonneg_right h3 h4
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · have : #{j | i ∈ L j} = 0 := by omega
      rw [card_eq_zero.1 this, sum_empty] at h1
      linarith
    · have h6 : (0 : ℚ) < q := by exact_mod_cast h0
      have := le_of_mul_le_mul_left (h2.trans h5) h6
      linarith
  -- counting incidences
  have hinc : ∑ i ∈ I, #{j | i ∈ L j} = Fintype.card ι * (q + 1) := by
    simp_rw [card_filter]
    rw [sum_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hLI j), hLc]
  have hcι : Fintype.card ι = q ^ 2 + q + 1 := by
    have h1 := card_nsmul_le_sum I _ _ hdeg
    rw [hinc, smul_eq_mul] at h1
    rw [← hI]
    exact le_antisymm hle (Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos q))
  have hdeg' : ∀ i ∈ I, #{j | i ∈ L j} = q + 1 := by
    have h1 : ∑ _i ∈ I, (q + 1) = ∑ i ∈ I, #{j | i ∈ L j} := by
      rw [hinc, sum_const, smul_eq_mul, hcι, hI]
    exact fun i hi => ((sum_eq_sum_iff_of_le hdeg).1 h1 i hi).symm
  -- two lines meet in one index
  have hone : ∀ j j', j ≠ j' → #(L j ∩ L j') = 1 := by
    intro j
    have h1 : ∑ j', #(L j ∩ L j') = (q + 1) * (q + 1) := by
      have h2 : ∑ i ∈ L j, #{j' | i ∈ L j'} = (q + 1) * (q + 1) := by
        rw [sum_congr rfl fun i hi => hdeg' i (hLI j hi), sum_const, hLc, smul_eq_mul]
      rw [← h2]
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j' _ => ?_
      rw [← card_filter, filter_mem_eq_inter]
    rw [← add_sum_erase _ _ (mem_univ j), inter_self, hLc] at h1
    have h3 : ∑ _j' ∈ univ.erase j, 1 = ∑ j' ∈ univ.erase j, #(L j ∩ L j') := by
      rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, hcι, smul_eq_mul]
      have : (q + 1) * (q + 1) = (q + 1) + (q ^ 2 + q) := by ring
      omega
    intro j' hj
    exact ((sum_eq_sum_iff_of_le fun j' _ => hLm j j').1 h3 j'
      (mem_erase.2 ⟨hj.symm, mem_univ _⟩)).symm
  -- two indices lie on one line
  have hpair : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → ∃ j, i ∈ L j ∧ i' ∈ L j := by
    intro i hi i' hi' hne
    have h1 : ∑ i' ∈ I, #{j | i ∈ L j ∧ i' ∈ L j} = (q + 1) * (q + 1) := by
      simp_rw [card_filter]
      rw [sum_comm]
      have h2 : ∀ j, ∑ i' ∈ I, (if i ∈ L j ∧ i' ∈ L j then 1 else 0)
          = if i ∈ L j then q + 1 else 0 := by
        intro j
        by_cases h : i ∈ L j
        · simp only [h, true_and, ite_true]
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hLI j), hLc]
        · simp [h]
      rw [sum_congr rfl fun j _ => h2 j, ← sum_filter, sum_const, hdeg' i hi, smul_eq_mul]
    rw [← add_sum_erase _ _ hi] at h1
    simp only [and_self] at h1
    rw [hdeg' i hi] at h1
    have hle1 : ∀ i' ∈ I.erase i, #{j | i ∈ L j ∧ i' ∈ L j} ≤ 1 := by
      intro i' hi'
      rw [card_le_one]
      intro j hj j' hj'
      by_contra hjj
      have h3 := hone j j' hjj
      rw [mem_filter] at hj hj'
      have h4 := card_le_one.1 h3.le i (mem_inter.2 ⟨hj.2.1, hj'.2.1⟩) i'
        (mem_inter.2 ⟨hj.2.2, hj'.2.2⟩)
      exact (mem_erase.1 hi').1 h4.symm
    have h3 : ∑ i' ∈ I.erase i, #{j | i ∈ L j ∧ i' ∈ L j} = ∑ _i' ∈ I.erase i, 1 := by
      rw [sum_const, card_erase_of_mem hi, hI, smul_eq_mul]
      have : (q + 1) * (q + 1) = (q + 1) + (q ^ 2 + q) := by ring
      omega
    have h4 := (sum_eq_sum_iff_of_le hle1).1 h3 i' (mem_erase.2 ⟨hne.symm, hi'⟩)
    obtain ⟨j, hj⟩ := card_pos.1 (h4 ▸ Nat.one_pos : 0 < #{j | i ∈ L j ∧ i' ∈ L j})
    exact ⟨j, (mem_filter.1 hj).2⟩
  -- every short signature is one of the lines
  have hall : ∀ z ∈ Z, ∃ j, L j = sig z := by
    intro z hz
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · -- one index only
      obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hcι]; omega)
      refine ⟨j, ?_⟩
      have h1 : #I = 1 := by rw [hI, h0]; norm_num
      rw [eq_of_subset_of_card_le (hLI j) (by rw [h1, hLc]; omega),
        eq_of_subset_of_card_le (hsub z hz) (by rw [h1, hcard z hz]; omega)]
    obtain ⟨i, hi, i', hi', hne⟩ := one_lt_card.1 (by rw [hcard z hz]; omega : 1 < #(sig z))
    obtain ⟨j, hj, hj'⟩ := hpair i (hsub z hz hi) i' (hsub z hz hi') hne
    refine ⟨j, ?_⟩
    by_contra hcon
    obtain ⟨p, hpL, hpM⟩ : ∃ p ∈ L j, p ∉ sig z := by
      by_contra! h
      exact hcon (eq_of_subset_of_card_le h (by rw [hLc, hcard z hz]))
    have hpI := hLI j hpL
    -- the lines through `p` divide the signature
    have h1 : ∑ j' with p ∈ L j', #(sig z ∩ L j') = q + 1 := by
      have h2 : ∀ a ∈ sig z, #{j' | p ∈ L j' ∧ a ∈ L j'} = 1 := by
        intro a ha
        have hpa : p ≠ a := fun h => hpM (h ▸ ha)
        obtain ⟨j₁, h₁, h₁'⟩ := hpair p hpI a (hsub z hz ha) hpa
        rw [card_eq_one]
        refine ⟨j₁, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, h₁, h₁'⟩, ?_⟩⟩
        intro j₂ h₂
        rw [mem_filter] at h₂
        by_contra hjj
        exact hpa (card_le_one.1 (hone j₂ j₁ hjj).le p (mem_inter.2 ⟨h₂.2.1, h₁⟩) a
          (mem_inter.2 ⟨h₂.2.2, h₁'⟩))
      have h3 : ∑ a ∈ sig z, #{j' | p ∈ L j' ∧ a ∈ L j'} = q + 1 := by
        rw [sum_congr rfl h2, sum_const, hcard z hz, smul_eq_mul, mul_one]
      rw [← h3]
      simp_rw [← filter_filter, card_filter _ (filter _ _)]
      rw [sum_comm]
      refine sum_congr rfl fun j' _ => ?_
      rw [← card_filter, filter_mem_eq_inter]
    have hjm : j ∈ ({j' | p ∈ L j'} : Finset ι) := mem_filter.2 ⟨mem_univ _, hpL⟩
    rw [← add_sum_erase _ _ hjm] at h1
    have h4 : 2 ≤ #(sig z ∩ L j) :=
      one_lt_card.2 ⟨i, mem_inter.2 ⟨hi, hj⟩, i', mem_inter.2 ⟨hi', hj'⟩, hne⟩
    have h5 : #(({j' | p ∈ L j'} : Finset ι).erase j) • 1
        ≤ ∑ j' ∈ ({j' | p ∈ L j'} : Finset ι).erase j, #(sig z ∩ L j') := by
      refine card_nsmul_le_sum _ _ _ fun j' _ => ?_
      obtain ⟨z', hz', h⟩ := hLZ j'
      rw [← h]; exact (hmeet z hz z' hz').card_pos
    rw [card_erase_of_mem hjm, hdeg' p hpI, smul_eq_mul, mul_one] at h5
    omega
  have himg : Z.image sig = univ.image L := by
    ext M
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨z, hz, h⟩ => h ▸ hall z hz, fun ⟨j, h⟩ => h ▸ hLZ j⟩
  rw [himg]
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, hcι]
  · rw [filter_image, card_image_of_injective _ hinj, hdeg' i hi]
  · intro A hA B hB hAB
    obtain ⟨j, -, rfl⟩ := mem_image.1 hA
    obtain ⟨j', -, rfl⟩ := mem_image.1 hB
    exact hone j j' fun h => hAB (h ▸ rfl)

end LineDeletion
