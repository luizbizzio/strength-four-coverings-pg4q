import DotLean002.UpperPG
import DotLean002.Foundation

namespace DotLean002
open Finset

/-- Restrict a finite covering to an embedded smaller point set and then
pad every restricted block to the original block size. -/
theorem pg_delete_and_pad
    {P I : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I]
    {v k b : ℕ} (e : Fin v ↪ P) (B : I → Finset P)
    (hI : Fintype.card I = b) (hkv : k ≤ v)
    (hcard : ∀ i, (B i).card = k)
    (hcover : ∀ S : Finset P, S.card = 3 → ∃ i, S ⊆ B i) :
    coveringNumber v k 3 ≤ b := by
  classical
  let R : I → Finset (Fin v) := fun i => univ.filter fun x => e x ∈ B i
  have hR : ∀ i, (R i).card ≤ k := by
    intro i
    have hsub : (R i).map e ⊆ B i := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp
      exact (Finset.mem_filter.mp hx).2
    have h := Finset.card_le_card hsub
    rw [Finset.card_map,hcard i] at h
    exact h
  have hpad : ∀ i, ∃ T : Finset (Fin v), R i ⊆ T ∧ T.card = k := by
    intro i
    apply Finset.exists_superset_card_eq (hR i)
    simpa using hkv
  choose T hsub hT using hpad
  let ei : I ≃ Fin b := Fintype.equivFinOfCardEq hI
  let family : Fin b → Finset (Fin v) := fun i => T (ei.symm i)
  have hfamily : Covers v k 3 b family := by
    constructor
    · intro i
      exact hT (ei.symm i)
    · intro S hS
      obtain ⟨i,hi⟩ := hcover (S.map e) (by simpa using hS)
      refine ⟨ei i, ?_⟩
      intro x hx
      have hmem : e x ∈ B i := hi (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
      have hrmem : x ∈ R i := Finset.mem_filter.mpr ⟨mem_univ _, hmem⟩
      have htmem := hsub i hrmem
      simpa [family] using htmem
  exact Nat.sInf_le (show b ∈ {n : ℕ | ∃ B' : Fin n → Finset (Fin v), Covers v k 3 n B'} from ⟨family,hfamily⟩)

theorem pg_upper_finite_field (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (hq : Fintype.card F = q) (hq4 : 4 ≤ q) :
    coveringNumber (q * planeSize q) (planeSize q) 3 ≤ q * planeSize q + 1 := by
  classical
  have hP : Fintype.card (PGPoint F) = q * planeSize q + 1 :=
    pgPoint_card q hq
  let ep : PGPoint F ≃ Fin (q * planeSize q + 1) := Fintype.equivFinOfCardEq hP
  let em : Fin (q * planeSize q) ↪ PGPoint F :=
    ⟨fun x => ep.symm x.castSucc, by
      intro x y h
      have he : (x.castSucc : Fin (q * planeSize q + 1)) = y.castSucc :=
        ep.symm.injective h
      have hv : (x.castSucc : Fin (q * planeSize q + 1)).val = y.castSucc.val :=
        congrArg Fin.val he
      exact Fin.ext hv⟩
  have hkv : planeSize q ≤ q * planeSize q := by
    calc
      planeSize q = 1 * planeSize q := by simp
      _ ≤ q * planeSize q := Nat.mul_le_mul_right _ (by omega)
  apply pg_delete_and_pad em (pgPlane (F := F)) hP hkv
  · intro i
    rw [pgPlane_card,hq]
  · exact pg_cover_three

/-- Every explicit prime power q = p^n, with n > 0, admits the covering.
The Galois field existence theorem is supplied by Mathlib, not an axiom. -/
theorem pg_upper_prime_power (p n : ℕ) (hp : Nat.Prime p) (hn : n ≠ 0)
    (hq : 4 ≤ p^n) :
    coveringNumber ((p^n) * planeSize (p^n)) (planeSize (p^n)) 3 ≤
      (p^n) * planeSize (p^n) + 1 := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p n) = p^n := by
    simpa only [← Nat.card_eq_fintype_card] using GaloisField.card p n hn
  exact pg_upper_finite_field (GaloisField p n) (p^n) hcard hq

theorem pg_upper_isPrimePow (q : ℕ) (hq4 : 4 ≤ q) (hq : IsPrimePow q) :
    coveringNumber (q * planeSize q) (planeSize q) 3 ≤ q * planeSize q + 1 := by
  obtain ⟨p,n,hp,hn,rfl⟩ := hq
  have hnp : Nat.Prime p := by
    first | exact Nat.prime_iff.mpr hp | exact Nat.prime_iff.mp hp
  exact pg_upper_prime_power p n hnp (by omega) hq4

#print axioms pg_delete_and_pad
#print axioms pg_upper_finite_field
#print axioms pg_upper_prime_power
#print axioms pg_upper_isPrimePow
end DotLean002
