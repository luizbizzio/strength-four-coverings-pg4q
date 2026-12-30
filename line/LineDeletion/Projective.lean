/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 9 of PROOF.md, corollary: the covering from the hyperplanes of `PG(4, q)`. Points
are the elements of `ℙ K (Fin 5 → K)`. Hyperplanes are given by the nonzero linear forms up to a factor, that is, by the
elements of `ℙ K (Module.Dual K (Fin 5 → K))`. Adapted from our project for the triple coverings.
-/
import LineDeletion.CoveringNumber
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

namespace LineDeletion

open Finset Module
open scoped LinearAlgebra.Projectivization

section Space

variable {K : Type} [Field K]

/-- A point lies in a subspace if and only if some (each) vector of the point does. -/
lemma rep_mem_iff {E : Type} [AddCommGroup E] [Module K E] (W : Submodule K E) (v : E)
    (hv : v ≠ 0) : (Projectivization.mk K v hv).rep ∈ W ↔ v ∈ W := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← ha]
  exact Submodule.smul_mem_iff_of_isUnit W a.isUnit

/-- The number of points of a subspace of dimension `n`. -/
lemma card_points [Finite K] {E : Type} [AddCommGroup E] [Module K E] (W : Submodule K E) {n : ℕ}
    (hW : finrank K W = n) :
    Nat.card {p : ℙ K E // p.rep ∈ W} = ∑ i ∈ range n, Nat.card K ^ i := by
  rw [← Projectivization.card_of_finrank K W hW]
  symm
  have hinj : Function.Injective W.subtype := W.injective_subtype
  have hmem : ∀ p : ℙ K W, (Projectivization.map W.subtype hinj p).rep ∈ W := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => rw [Projectivization.map_mk, rep_mem_iff]; exact v.2
  refine Nat.card_congr (Equiv.ofBijective
    (fun p => ⟨Projectivization.map W.subtype hinj p, hmem p⟩) ⟨fun p p' hpp => ?_, fun p => ?_⟩)
  · exact Projectivization.map_injective W.subtype hinj (congrArg Subtype.val hpp)
  · obtain ⟨p, hp⟩ := p
    refine ⟨Projectivization.mk K (⟨p.rep, hp⟩ : W) fun h0 =>
      p.rep_ne_zero (congrArg Subtype.val h0), ?_⟩
    apply Subtype.ext
    dsimp only
    rw [Projectivization.map_mk]
    exact p.mk_rep

/-- The kernel of a nonzero linear form on a space of dimension `n + 1` has dimension `n`. -/
lemma finrank_ker_form {E : Type} [AddCommGroup E] [Module K E] [Module.Finite K E] {n : ℕ}
    (hE : finrank K E = n + 1) (φ : Dual K E) (hφ : φ ≠ 0) : finrank K (LinearMap.ker φ) = n := by
  have h1 := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hφ), finrank_top, finrank_self, hE] at h1
  omega

/-- The points of `PG(4, q)`. -/
abbrev Pt (K : Type) [Field K] : Type := ℙ K (Fin 5 → K)

/-- The hyperplanes of `PG(4, q)`. -/
abbrev Pl (K : Type) [Field K] : Type := ℙ K (Dual K (Fin 5 → K))

/-- The point `p` lies in the hyperplane `a`. -/
def Inc (a : Pl K) (p : Pt K) : Prop := a.rep p.rep = 0

variable [Finite K]

instance : Finite (Pl K) := by
  have : Finite (Dual K (Fin 5 → K)) := Module.finite_of_finite K
  infer_instance

lemma card_Pt : Nat.card (Pt K) = Nat.card K ^ 4 + Nat.card K ^ 3 + Nat.card K ^ 2 + Nat.card K + 1 := by
  rw [Projectivization.card_of_finrank K _ (finrank_fin_fun K (n := 5))]
  simp only [sum_range_succ, sum_range_zero]; ring

lemma card_Pl : Nat.card (Pl K) = Nat.card K ^ 4 + Nat.card K ^ 3 + Nat.card K ^ 2 + Nat.card K + 1 := by
  have h : finrank K (Dual K (Fin 5 → K)) = 5 := by
    rw [Subspace.dual_finrank_eq, finrank_fin_fun]
  rw [Projectivization.card_of_finrank K _ h]
  simp only [sum_range_succ, sum_range_zero]; ring

/-- Every hyperplane has `q ^ 3 + q ^ 2 + q + 1` points. -/
lemma card_plane (a : Pl K) : Nat.card {p : Pt K // Inc a p} = 
    Nat.card K ^ 3 + Nat.card K ^ 2 + Nat.card K + 1 := by
  have h := card_points (LinearMap.ker a.rep)
    (finrank_ker_form (n := 4) (finrank_fin_fun K) a.rep a.rep_ne_zero)
  simp only [LinearMap.mem_ker] at h
  unfold Inc
  rw [h]
  simp only [sum_range_succ, sum_range_zero]; ring

/-- Any four points lie in a common hyperplane. -/
lemma exists_plane (T : Finset (Pt K)) (hT : #T ≤ 4) : ∃ a : Pl K, ∀ p ∈ T, Inc a p := by
  let ev : Dual K (Fin 5 → K) →ₗ[K] (T → K) :=
    { toFun := fun φ p => φ p.1.rep
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hlt : finrank K (T → K) < finrank K (Dual K (Fin 5 → K)) := by
    rw [Subspace.dual_finrank_eq, finrank_fin_fun, finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  refine ⟨Projectivization.mk K φ hφ0, fun p hp => ?_⟩
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K φ hφ0
  have h0 : ev φ = 0 := hφ
  have h1 : φ p.rep = 0 := congrFun h0 ⟨p, hp⟩
  change (Projectivization.mk K φ hφ0).rep p.rep = 0
  rw [← hu]
  change u • φ p.rep = 0
  rw [h1, smul_zero]

/-- There is a line: a set of `q + 1` points that meets every hyperplane. -/
lemma exists_line : ∃ M : Finset (Pt K), #M = Nat.card K + 1 ∧ ∀ a : Pl K, ∃ p ∈ M, Inc a p := by
  classical
  have : Fintype (Pt K) := Fintype.ofFinite _
  let f : (Fin 5 → K) →ₗ[K] (Fin 3 → K) := LinearMap.funLeft K K (Fin.castLE (by norm_num))
  have hf : Function.Surjective f :=
    LinearMap.funLeft_surjective_of_injective K K _ (Fin.castLE_injective _)
  have hL : finrank K (LinearMap.ker f) = 2 := by
    have h1 := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hf, finrank_top, finrank_fin_fun, finrank_fin_fun] at h1
    omega
  refine ⟨({p : Pt K | p.rep ∈ LinearMap.ker f} : Finset (Pt K)), ?_, fun a => ?_⟩
  · have h := card_points (LinearMap.ker f) hL
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [h]
    simp only [sum_range_succ, sum_range_zero]; ring
  · have hlt : finrank K K < finrank K (LinearMap.ker f) := by rw [hL, finrank_self]; norm_num
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := a.rep.comp (LinearMap.ker f).subtype) hlt)
    have hv0' : (v : Fin 5 → K) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
    refine ⟨Projectivization.mk K (v : Fin 5 → K) hv0', ?_, ?_⟩
    · rw [mem_filter]
      exact ⟨mem_univ _, (rep_mem_iff _ _ hv0').2 v.2⟩
    · have h1 : (v : Fin 5 → K) ∈ LinearMap.ker a.rep := hv
      exact LinearMap.mem_ker.1 ((rep_mem_iff _ _ hv0').2 h1)

/-- Delete the points of `M` from `PG(4, q)`. If every hyperplane keeps at most `k` points, there is a
covering with at most as many blocks as there are hyperplanes. -/
theorem covering_of_deleted (M : Finset (Pt K)) (v k : ℕ) (hv : v + #M = Nat.card (Pt K))
    (hkv : k ≤ v) (hk : ∀ a : Pl K, Nat.card {p : Pt K // Inc a p ∧ p ∉ M} ≤ k) :
    ∃ 𝓑 : Finset (Finset (Fin v)), IsCovering v k 4 𝓑 ∧
      #𝓑 ≤ Nat.card K ^ 4 + Nat.card K ^ 3 + Nat.card K ^ 2 + Nat.card K + 1 := by
  classical
  have : Fintype (Pt K) := Fintype.ofFinite _
  have : Fintype (Pl K) := Fintype.ofFinite _
  have hX : Fintype.card {p : Pt K // p ∉ M} = v := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, ← Nat.card_eq_fintype_card, ← hv]
    omega
  let e : {p : Pt K // p ∉ M} ≃ Fin v := Fintype.equivFinOfCardEq hX
  -- the reduced hyperplane, as a set of points of `Fin v`
  let A : Pl K → Finset (Fin v) := fun a => {i | Inc a (e.symm i).1}
  have hA : ∀ a, #(A a) ≤ k := fun a => by
    refine le_trans (le_of_eq ?_) (hk a)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun i => ⟨(e.symm i.1).1, i.2, (e.symm i.1).2⟩,
      fun p => ⟨e ⟨p.1, p.2.2⟩, by simpa using p.2.1⟩, fun i => ?_, fun p => ?_⟩
    · simp
    · simp
  have hex : ∀ a, ∃ B : Finset (Fin v), A a ⊆ B ∧ #B = k := fun a =>
    Finset.exists_superset_card_eq (hA a) (by rw [Fintype.card_fin]; exact hkv)
  choose B hAB hB using hex
  refine ⟨univ.image B, ⟨fun C hC => ?_, fun T hT => ?_⟩, ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hC
    exact hB a
  · obtain ⟨a, ha⟩ := exists_plane (T.image fun i => (e.symm i).1) (card_image_le.trans hT.le)
    refine ⟨B a, mem_image_of_mem B (mem_univ a), fun i hi => hAB a ?_⟩
    exact mem_filter.2 ⟨mem_univ i, ha _ (mem_image_of_mem _ hi)⟩
  · refine card_image_le.trans (le_of_eq ?_)
    rw [card_univ, ← Nat.card_eq_fintype_card, card_Pl]

end Space

/-- For every prime power `q` there is a field with `q` elements. -/
lemma exists_field {q : ℕ} (hq : IsPrimePow q) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).1 hq
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨GaloisField p n, inferInstance, ?_, GaloisField.card p n hn.ne'⟩
  exact Nat.finite_of_card_ne_zero (by rw [GaloisField.card p n hn.ne']; exact (pow_pos hp.pos n).ne')

/-- The construction: delete the points of a line of `PG(4, q)`. -/
theorem construction {q : ℕ} (hq : IsPrimePow q) :
    ∃ 𝓑 : Finset (Finset (Fin (q ^ 4 + q ^ 3 + q ^ 2))),
      IsCovering (q ^ 4 + q ^ 3 + q ^ 2) (q ^ 3 + q ^ 2 + q) 4 𝓑 ∧
        #𝓑 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  classical
  obtain ⟨K, _, _, rfl⟩ := exists_field hq
  have : Fintype (Pt K) := Fintype.ofFinite _
  obtain ⟨M, hM, hmeet⟩ := exists_line (K := K)
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  refine covering_of_deleted M _ _ (by rw [hM, card_Pt]; ring) ?_ fun a => ?_
  · have : Nat.card K ≤ Nat.card K ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  · obtain ⟨p, hp, hpa⟩ := hmeet a
    have h2 := card_plane a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2 ⊢
    have h3 : insert p ({p | Inc a p ∧ p ∉ M} : Finset (Pt K)) ⊆ ({p | Inc a p} : Finset (Pt K)) := by
      refine insert_subset (mem_filter.2 ⟨mem_univ _, hpa⟩) fun z hz => ?_
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩
    have h4 := card_le_card h3
    rw [card_insert_of_notMem fun h0 => (mem_filter.1 h0).2.2 hp, h2] at h4
    omega

end LineDeletion
