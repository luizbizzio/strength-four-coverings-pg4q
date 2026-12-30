import DotLean003.UpperPG
import DotLean002.Foundation

namespace DotLean003
open Finset
open DotLean002

/-- Restrict a finite covering to an embedded smaller point set and then
pad every restricted block to the original block size. -/
theorem pg4_delete_and_pad
    {P I : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I]
    {v k b : ℕ} (e : Fin v ↪ P) (B : I → Finset P)
    (hI : Fintype.card I = b) (hkv : k ≤ v)
    (hcard : ∀ i, (B i).card = k)
    (hcover : ∀ S : Finset P, S.card = 4 → ∃ i, S ⊆ B i) :
    coveringNumber v k 4 ≤ b := by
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
  have hfamily : Covers v k 4 b family := by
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
  exact Nat.sInf_le (show b ∈ {n : ℕ | ∃ B' : Fin n → Finset (Fin v), Covers v k 4 n B'} from ⟨family,hfamily⟩)


theorem pg4_upper_finite_field (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (hq : Fintype.card F = q) (hq3 : 3 ≤ q) :
    coveringNumber (v q) (k q) 4 ≤ v q + 1 := by
  classical
  have hP : Fintype.card (PG4Point F) = v q + 1 :=
    pg4Point_card q hq
  let ep : PG4Point F ≃ Fin (v q + 1) := Fintype.equivFinOfCardEq hP
  let em : Fin (v q) ↪ PG4Point F :=
    ⟨fun x => ep.symm x.castSucc, by
      intro x y h
      have he : (x.castSucc : Fin (v q + 1)) = y.castSucc :=
        ep.symm.injective h
      have hv : (x.castSucc : Fin (v q + 1)).val = y.castSucc.val :=
        congrArg Fin.val he
      exact Fin.ext hv⟩
  have hkv : k q ≤ v q := k_le_v (by omega)
  apply pg4_delete_and_pad em (pg4Hyperplane (F := F)) hP hkv
  · intro i
    exact pg4Hyperplane_card q hq i
  · exact pg4_cover_four

theorem pg4_upper_prime_power (p n : ℕ) (hp : Nat.Prime p) (hn : n ≠ 0)
    (hq : 3 ≤ p^n) :
    coveringNumber (v (p^n)) (k (p^n)) 4 ≤ v (p^n) + 1 := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p n) = p^n := by
    simpa only [← Nat.card_eq_fintype_card] using GaloisField.card p n hn
  exact pg4_upper_finite_field (GaloisField p n) (p^n) hcard hq

theorem pg4_upper_isPrimePow (q : ℕ) (hq3 : 3 ≤ q) (hq : IsPrimePow q) :
    coveringNumber (v q) (k q) 4 ≤ v q + 1 := by
  obtain ⟨p,n,hp,hn,rfl⟩ := hq
  have hnp : Nat.Prime p := by
    first | exact Nat.prime_iff.mpr hp | exact Nat.prime_iff.mp hp
  exact pg4_upper_prime_power p n hnp (by omega) hq3

/-- Unconditional upper bound for every prime power q ≥ 3, expressed as
    ordinary covering number without any geometric assumptions on the
    covering space. -/
theorem C_strength4_upper (q : ℕ) (hq3 : 3 ≤ q) (hq : IsPrimePow q) :
    coveringNumber (q^4+q^3+q^2+q) (q^3+q^2+q+1) 4 ≤
      q^4+q^3+q^2+q+1 := by
  simpa only [v_expansion,k_expansion] using pg4_upper_isPrimePow q hq3 hq

#print axioms pg4_delete_and_pad
#print axioms pg4_upper_finite_field
#print axioms pg4_upper_prime_power
#print axioms pg4_upper_isPrimePow
#print axioms C_strength4_upper
end DotLean003
