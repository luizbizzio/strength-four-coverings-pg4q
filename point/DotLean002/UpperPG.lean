import DotLean002.Types
import Mathlib.FieldTheory.Finite.GaloisField

/-!
The planes of PG(3,F), coordinatized without a choice of representatives:
a projective point has the first nonzero coordinate normalized to 1;
a normal covector has the last nonzero coordinate normalized to 1.
The latter convention makes removing the pivot coordinate of a point in
the hyperplane preserve normalized projective coordinates.
-/
namespace DotLean002
open Finset

section FieldGeometry
variable {F : Type*} [Field F]

abbrev PGPoint (F : Type*) := (F × F × F) ⊕ ((F × F) ⊕ (F ⊕ Unit))
abbrev PGPlanePoint (F : Type*) := (F × F) ⊕ (F ⊕ Unit)
abbrev PGQuad (F : Type*) := F × F × F × F

def pgVector : PGPoint F → PGQuad F
  | .inl (a,b,c) => (1,a,b,c)
  | .inr (.inl (b,c)) => (0,1,b,c)
  | .inr (.inr (.inl c)) => (0,0,1,c)
  | .inr (.inr (.inr _)) => (0,0,0,1)

def pgNormal : PGPoint F → PGQuad F
  | .inl (a,b,c) => (c,b,a,1)
  | .inr (.inl (b,c)) => (c,b,1,0)
  | .inr (.inr (.inl c)) => (c,1,0,0)
  | .inr (.inr (.inr _)) => (1,0,0,0)

def pgDot (x y : PGQuad F) : F :=
  x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 + x.2.2.2*y.2.2.2

def pgScale (s : F) (x : PGQuad F) : PGQuad F :=
  (s*x.1,s*x.2.1,s*x.2.2.1,s*x.2.2.2)

theorem pgDot_scale (x y : PGQuad F) (s : F) :
    pgDot x (pgScale s y) = s * pgDot x y := by
  unfold pgDot pgScale
  ring

theorem pgDot_sub (x y z : PGQuad F) :
    pgDot x (y-z) = pgDot x y - pgDot x z := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  rcases z with ⟨i,j,k,l⟩
  change a*(e-i)+b*(f-j)+c*(g-k)+d*(h-l) =
    (a*e+b*f+c*g+d*h)-(a*i+b*j+c*k+d*l)
  ring

/-- Normalize any nonzero normal vector, preserving the corresponding plane. -/
theorem pg_normalize (v : PGQuad F) (hv : v ≠ 0) :
    ∃ n : PGPoint F, ∃ s : F, s ≠ 0 ∧ v = pgScale s (pgNormal n) := by
  have cancel (a s : F) (hs : s ≠ 0) : s*(a/s) = a := by
    field_simp [hs] <;> ring
  rcases v with ⟨a,b,c,d⟩
  by_cases hd : d = 0
  · subst d
    by_cases hc : c = 0
    · subst c
      by_cases hb : b = 0
      · subst b
        have ha : a ≠ 0 := by
          intro ha
          subst a
          exact hv rfl
        refine ⟨.inr (.inr (.inr ())), a, ha, ?_⟩
        simp [pgScale, pgNormal]
      · refine ⟨.inr (.inr (.inl (a/b))), b, hb, ?_⟩
        simp [pgScale, pgNormal, cancel a b hb]
    · refine ⟨.inr (.inl (b/c,a/c)), c, hc, ?_⟩
      simp [pgScale, pgNormal, cancel a c hc, cancel b c hc]
  · refine ⟨.inl (c/d,b/d,a/d), d, hd, ?_⟩
    simp [pgScale, pgNormal, cancel a d hd, cancel b d hd, cancel c d hd]

/-- Delete the final nonzero normal coordinate and solve for it instead.
Each chart is an explicit projective embedding of a 3-coordinate plane. -/
def pgPlaneEmbed : PGPoint F → PGPlanePoint F → PGPoint F
  | .inl (a,b,c), .inl (x,y) => .inl (x,y,-(c+b*x+a*y))
  | .inl (a,b,c), .inr (.inl y) => .inr (.inl (y,-(b+a*y)))
  | .inl (a,b,c), .inr (.inr _) => .inr (.inr (.inl (-a)))
  | .inr (.inl (b,c)), .inl (x,z) => .inl (x,-(c+b*x),z)
  | .inr (.inl (b,c)), .inr (.inl z) => .inr (.inl (-b,z))
  | .inr (.inl (b,c)), .inr (.inr _) => .inr (.inr (.inr ()))
  | .inr (.inr (.inl c)), .inl (y,z) => .inl (-c,y,z)
  | .inr (.inr (.inl c)), .inr (.inl z) => .inr (.inr (.inl z))
  | .inr (.inr (.inl c)), .inr (.inr _) => .inr (.inr (.inr ()))
  | .inr (.inr (.inr _)), .inl (y,z) => .inr (.inl (y,z))
  | .inr (.inr (.inr _)), .inr (.inl z) => .inr (.inr (.inl z))
  | .inr (.inr (.inr _)), .inr (.inr _) => .inr (.inr (.inr ()))

theorem pgPlaneEmbed_incident (n : PGPoint F) (x : PGPlanePoint F) :
    pgDot (pgVector (pgPlaneEmbed n x)) (pgNormal n) = 0 := by
  rcases n with ⟨a,b,c⟩ | ⟨b,c⟩ | c | u
  all_goals rcases x with ⟨x,y⟩ | z | u'
  all_goals simp [pgPlaneEmbed, pgVector, pgNormal, pgDot]
    <;> ring

theorem pgPlaneEmbed_injective (n : PGPoint F) :
    Function.Injective (pgPlaneEmbed n) := by
  intro X Y h
  rcases n with ⟨a,b,c⟩ | ⟨b,c⟩ | c | u
  all_goals rcases X with ⟨x,y⟩ | z | u'
  all_goals rcases Y with ⟨x',y'⟩ | z' | v'
  all_goals simp_all [pgPlaneEmbed]
    <;> aesop

/-- The normalized points annihilated by a normal are precisely its plane. -/
theorem pgPlaneEmbed_surjective (n p : PGPoint F)
    (hp : pgDot (pgVector p) (pgNormal n) = 0) :
    ∃ x : PGPlanePoint F, pgPlaneEmbed n x = p := by
  rcases n with ⟨a,b,c⟩ | ⟨b,c⟩ | c | u
  · rcases p with ⟨x,y,z⟩ | ⟨y,z⟩ | z | u'
    · refine ⟨.inl (x,y), ?_⟩
      simp [pgPlaneEmbed,pgDot,pgVector,pgNormal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inl y), ?_⟩
      simp [pgPlaneEmbed,pgDot,pgVector,pgNormal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inr ()), ?_⟩
      simp [pgPlaneEmbed,pgDot,pgVector,pgNormal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · simp [pgDot,pgVector,pgNormal] at hp
  · rcases p with ⟨x,y,z⟩ | ⟨y,z⟩ | z | u'
    · refine ⟨.inl (x,z), ?_⟩
      simp [pgPlaneEmbed,pgDot,pgVector,pgNormal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inl z), ?_⟩
      simp [pgPlaneEmbed,pgDot,pgVector,pgNormal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · simp [pgDot,pgVector,pgNormal] at hp
    · exact ⟨.inr (.inr ()), by cases u'; rfl⟩
  · rcases p with ⟨x,y,z⟩ | ⟨y,z⟩ | z | u'
    · refine ⟨.inl (y,z), ?_⟩
      simp [pgPlaneEmbed,pgDot,pgVector,pgNormal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · simp [pgDot,pgVector,pgNormal] at hp
    · exact ⟨.inr (.inl z), rfl⟩
    · exact ⟨.inr (.inr ()), by cases u'; rfl⟩
  · rcases p with ⟨x,y,z⟩ | ⟨y,z⟩ | z | u'
    · simp [pgDot,pgVector,pgNormal] at hp
    · exact ⟨.inl (y,z), rfl⟩
    · exact ⟨.inr (.inl z), rfl⟩
    · exact ⟨.inr (.inr ()), by cases u'; rfl⟩

end FieldGeometry

section FiniteGeometry
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def pgPlane (n : PGPoint F) : Finset (PGPoint F) :=
  univ.map ⟨pgPlaneEmbed n, pgPlaneEmbed_injective n⟩

theorem pgPlane_mem (n p : PGPoint F) :
    p ∈ pgPlane n ↔ pgDot (pgVector p) (pgNormal n) = 0 := by
  constructor
  · intro hp
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hp
    change pgPlaneEmbed n x = p at hx
    rw [← hx]
    exact pgPlaneEmbed_incident n x
  · intro hp
    obtain ⟨x,hx⟩ := pgPlaneEmbed_surjective n p hp
    exact Finset.mem_map.mpr ⟨x, mem_univ _, hx⟩

theorem pgPlane_card (n : PGPoint F) :
    (pgPlane n).card = planeSize (Fintype.card F) := by
  simp [pgPlane, PGPlanePoint, planeSize, Fintype.card_sum, Fintype.card_prod]
  <;> ring
  
theorem pgPoint_card (q : ℕ) (hq : Fintype.card F = q) :
    Fintype.card (PGPoint F) = q * planeSize q + 1 := by
  simp [PGPoint, hq, planeSize, Fintype.card_sum, Fintype.card_prod]
  <;> ring

/-- All three projective points lie on a hyperplane. No geometric axiom is
assumed: a normal exists by the pigeonhole bound F⁴ > F³. -/
theorem pg_three_plane (a b c : PGPoint F) :
    ∃ n : PGPoint F, a ∈ pgPlane n ∧ b ∈ pgPlane n ∧ c ∈ pgPlane n := by
  classical
  let f : PGQuad F → F × F × F :=
    fun v => (pgDot (pgVector a) v, pgDot (pgVector b) v, pgDot (pgVector c) v)
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hlt : Fintype.card (F × F × F) < Fintype.card (PGQuad F) := by
    simp only [PGQuad, Fintype.card_prod]
    have hp : 0 < Fintype.card F := by omega
    have hbase : Fintype.card F < Fintype.card F * Fintype.card F := by
      simpa using Nat.mul_lt_mul_of_pos_left hq hp
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hbase hp) hp
  have hn : ¬ Function.Injective f := by
    intro hf
    exact (not_le_of_gt hlt) (Fintype.card_le_of_injective f hf)
  have hcollision : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra h
    apply hn
    intro x y heq
    by_contra hne
    exact h ⟨x,y,heq,hne⟩
  obtain ⟨x,y,hxy,hne⟩ := hcollision
  have hdiff : x-y ≠ (0 : PGQuad F) := sub_ne_zero.mpr hne
  obtain ⟨n,s,hs,hnormal⟩ := pg_normalize (x-y) hdiff
  have ha : pgDot (pgVector a) (x-y) = 0 := by
    rw [pgDot_sub, show pgDot (pgVector a) x = pgDot (pgVector a) y from congrArg Prod.fst hxy, sub_self]
  have hb : pgDot (pgVector b) (x-y) = 0 := by
    rw [pgDot_sub, show pgDot (pgVector b) x = pgDot (pgVector b) y from congrArg (fun t => t.2.1) hxy, sub_self]
  have hc : pgDot (pgVector c) (x-y) = 0 := by
    rw [pgDot_sub, show pgDot (pgVector c) x = pgDot (pgVector c) y from congrArg (fun t => t.2.2) hxy, sub_self]
  rw [hnormal, pgDot_scale] at ha hb hc
  refine ⟨n,(pgPlane_mem n a).mpr ?_,(pgPlane_mem n b).mpr ?_,(pgPlane_mem n c).mpr ?_⟩
  · exact (mul_eq_zero.mp ha).resolve_left hs
  · exact (mul_eq_zero.mp hb).resolve_left hs
  · exact (mul_eq_zero.mp hc).resolve_left hs

theorem pg_cover_three (S : Finset (PGPoint F)) (hS : S.card = 3) :
    ∃ n : PGPoint F, S ⊆ pgPlane n := by
  classical
  let e : Fin 3 ≃ ↥S :=
    (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  obtain ⟨n,h0,h1,h2⟩ := pg_three_plane (e 0).val (e 1).val (e 2).val
  refine ⟨n, ?_⟩
  intro p hp
  obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
  have hval : (e i).val = p := congrArg Subtype.val hi
  rw [← hval]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end FiniteGeometry
#print axioms pg_normalize
#print axioms pgPlaneEmbed_incident
#print axioms pgPlaneEmbed_injective
#print axioms pgPlaneEmbed_surjective
#print axioms pgPlane_mem
#print axioms pgPlane_card
#print axioms pgPoint_card
#print axioms pg_three_plane
#print axioms pg_cover_three
end DotLean002
