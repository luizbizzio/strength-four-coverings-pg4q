import DotLean003.Parameters
import DotLean002.UpperPG
import Mathlib.FieldTheory.Finite.GaloisField

namespace DotLean003
open Finset
open DotLean002

section Geometry
variable {F : Type*} [Field F]

/-- Projective points in five dimensions, canonicalized by the first
    nonzero coordinate; covector normals use the last nonzero coordinate. -/
abbrev PG4Point (F : Type*) := (F × F × F × F) ⊕ PGPoint F
abbrev PG5Tuple (F : Type*) := F × F × F × F × F

def pg4Vector : PG4Point F → PG5Tuple F
  | .inl (x, y, z, w) => (1, x, y, z, w)
  | .inr (.inl (y, z, w)) => (0, 1, y, z, w)
  | .inr (.inr (.inl (z, w))) => (0, 0, 1, z, w)
  | .inr (.inr (.inr (.inl w))) => (0, 0, 0, 1, w)
  | .inr (.inr (.inr (.inr u))) => (0, 0, 0, 0, 1)

def pg4Normal : PG4Point F → PG5Tuple F
  | .inl (a, b, c, d) => (d, c, b, a, 1)
  | .inr (.inl (a, b, c)) => (c, b, a, 1, 0)
  | .inr (.inr (.inl (a, b))) => (b, a, 1, 0, 0)
  | .inr (.inr (.inr (.inl a))) => (a, 1, 0, 0, 0)
  | .inr (.inr (.inr (.inr u))) => (1, 0, 0, 0, 0)


def pg4Dot (x y : PG5Tuple F) : F :=
  x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 +
    x.2.2.2.1*y.2.2.2.1 + x.2.2.2.2*y.2.2.2.2

def pg4Scale (s : F) (x : PG5Tuple F) : PG5Tuple F :=
  (s*x.1,s*x.2.1,s*x.2.2.1,s*x.2.2.2.1,s*x.2.2.2.2)

theorem pg4Dot_scale (x y : PG5Tuple F) (s : F) :
    pg4Dot x (pg4Scale s y) = s * pg4Dot x y := by
  unfold pg4Dot pg4Scale
  ring

theorem pg4Dot_sub (x y z : PG5Tuple F) :
    pg4Dot x (y-z) = pg4Dot x y - pg4Dot x z := by
  rcases x with ⟨a,b,c,d,e⟩
  rcases y with ⟨f,g,h,i,j⟩
  rcases z with ⟨k,l,m,n,o⟩
  change a*(f-k)+b*(g-l)+c*(h-m)+d*(i-n)+e*(j-o) =
    (a*f+b*g+c*h+d*i+e*j)-(a*k+b*l+c*m+d*n+e*o)
  ring

theorem pg4_normalize (z : PG5Tuple F) (hz : z ≠ 0) :
    ∃ n : PG4Point F, ∃ s : F, s ≠ 0 ∧ z = pg4Scale s (pg4Normal n) := by
  have cancel (a s : F) (hs : s ≠ 0) : s*(a/s) = a := by
    field_simp [hs] <;> ring
  rcases z with ⟨a,b,c,d,e⟩
  by_cases he : e = 0
  · subst e
    by_cases hd : d = 0
    · subst d
      by_cases hc : c = 0
      · subst c
        by_cases hb : b = 0
        · subst b
          have ha : a ≠ 0 := by
            intro ha
            subst a
            exact hz rfl
          refine ⟨.inr (.inr (.inr (.inr ()))), a, ha, ?_⟩
          simp [pg4Scale, pg4Normal]
        · refine ⟨.inr (.inr (.inr (.inl (a/b)))), b, hb, ?_⟩
          simp [pg4Scale, pg4Normal, cancel a b hb]
      · refine ⟨.inr (.inr (.inl (b/c, a/c))), c, hc, ?_⟩
        simp [pg4Scale, pg4Normal, cancel a c hc, cancel b c hc]
    · refine ⟨.inr (.inl (c/d, b/d, a/d)), d, hd, ?_⟩
      simp [pg4Scale, pg4Normal, cancel a d hd, cancel b d hd, cancel c d hd]
  · refine ⟨.inl (d/e, c/e, b/e, a/e), e, he, ?_⟩
    simp [pg4Scale, pg4Normal, cancel a e he, cancel b e he, cancel c e he, cancel d e he]


/-- All normalized points of the hyperplane are obtained by solving for
    the last nonzero normal coordinate in an arbitrary normalized 4-vector. -/
def pg4Embed : PG4Point F → PGPoint F → PG4Point F
  | .inl (a, b, c, d), .inl (x, y, z) => .inl (x, y, z, (-(d+c*x+b*y+a*z)))
  | .inl (a, b, c, d), .inr (.inl (y, z)) => .inr (.inl (y, z, (-(c+b*y+a*z))))
  | .inl (a, b, c, d), .inr (.inr (.inl z)) => .inr (.inr (.inl (z, (-(b+a*z)))))
  | .inl (a, b, c, d), .inr (.inr (.inr u2)) => .inr (.inr (.inr (.inl ((-(a))))))
  | .inr (.inl (a, b, c)), .inl (x, y, z) => .inl (x, y, (-(c+b*x+a*y)), z)
  | .inr (.inl (a, b, c)), .inr (.inl (y, z)) => .inr (.inl (y, (-(b+a*y)), z))
  | .inr (.inl (a, b, c)), .inr (.inr (.inl z)) => .inr (.inr (.inl ((-(a)), z)))
  | .inr (.inl (a, b, c)), .inr (.inr (.inr u2)) => .inr (.inr (.inr (.inr ())))
  | .inr (.inr (.inl (a, b))), .inl (x, y, z) => .inl (x, (-(b+a*x)), y, z)
  | .inr (.inr (.inl (a, b))), .inr (.inl (y, z)) => .inr (.inl ((-(a)), y, z))
  | .inr (.inr (.inl (a, b))), .inr (.inr (.inl z)) => .inr (.inr (.inr (.inl (z))))
  | .inr (.inr (.inl (a, b))), .inr (.inr (.inr u2)) => .inr (.inr (.inr (.inr ())))
  | .inr (.inr (.inr (.inl a))), .inl (x, y, z) => .inl ((-(a)), x, y, z)
  | .inr (.inr (.inr (.inl a))), .inr (.inl (y, z)) => .inr (.inr (.inl (y, z)))
  | .inr (.inr (.inr (.inl a))), .inr (.inr (.inl z)) => .inr (.inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inl a))), .inr (.inr (.inr u2)) => .inr (.inr (.inr (.inr ())))
  | .inr (.inr (.inr (.inr u))), .inl (x, y, z) => .inr (.inl (x, y, z))
  | .inr (.inr (.inr (.inr u))), .inr (.inl (y, z)) => .inr (.inr (.inl (y, z)))
  | .inr (.inr (.inr (.inr u))), .inr (.inr (.inl z)) => .inr (.inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inr u))), .inr (.inr (.inr u2)) => .inr (.inr (.inr (.inr ())))


theorem pg4Embed_incident (n : PG4Point F) (p : PGPoint F) :
    pg4Dot (pg4Vector (pg4Embed n p)) (pg4Normal n) = 0 := by
  rcases n with ⟨a,b,c,d⟩ | ⟨a,b,c⟩ | ⟨a,b⟩ | a | u
  all_goals rcases p with ⟨x,y,z⟩ | ⟨y,z⟩ | z | u'
  all_goals simp [pg4Embed,pg4Vector,pg4Normal,pg4Dot] <;> ring

set_option maxHeartbeats 1200000 in
theorem pg4Embed_injective (n : PG4Point F) : Function.Injective (pg4Embed n) := by
  intro X Y h
  rcases n with ⟨a,b,c,d⟩ | ⟨a,b,c⟩ | ⟨a,b⟩ | a | u
  all_goals rcases X with ⟨x,y,z⟩ | ⟨y,z⟩ | z | u'
  all_goals rcases Y with ⟨x',y',z'⟩ | ⟨y',z'⟩ | z' | v'
  all_goals simp_all [pg4Embed] <;> aesop

theorem pg4Embed_surjective (n p : PG4Point F)
    (hp : pg4Dot (pg4Vector p) (pg4Normal n) = 0) :
    ∃ x : PGPoint F, pg4Embed n x = p := by
  rcases n with ⟨a,b,c,d⟩ | ⟨a,b,c⟩ | ⟨a,b⟩ | a | u
  · rcases p with ⟨x,y,z,w⟩ | ⟨y,z,w⟩ | ⟨z,w⟩ | w | u'
    · refine ⟨.inl (x, y, z), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inl (y, z)), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inr (.inl (z))), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inr (.inr ())), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · simp [pg4Dot,pg4Vector,pg4Normal] at hp
  · rcases p with ⟨x,y,z,w⟩ | ⟨y,z,w⟩ | ⟨z,w⟩ | w | u'
    · refine ⟨.inl (x, y, w), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inl (y, w)), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inr (.inl (w))), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · simp [pg4Dot,pg4Vector,pg4Normal] at hp
    · refine ⟨.inr (.inr (.inr ())), ?_⟩
      first | rfl | (cases u'; rfl)
  · rcases p with ⟨x,y,z,w⟩ | ⟨y,z,w⟩ | ⟨z,w⟩ | w | u'
    · refine ⟨.inl (x, z, w), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · refine ⟨.inr (.inl (z, w)), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · simp [pg4Dot,pg4Vector,pg4Normal] at hp
    · refine ⟨.inr (.inr (.inl (w))), ?_⟩
      first | rfl | (cases u'; rfl)
    · refine ⟨.inr (.inr (.inr ())), ?_⟩
      first | rfl | (cases u'; rfl)
  · rcases p with ⟨x,y,z,w⟩ | ⟨y,z,w⟩ | ⟨z,w⟩ | w | u'
    · refine ⟨.inl (y, z, w), ?_⟩
      simp [pg4Embed,pg4Dot,pg4Vector,pg4Normal] at hp ⊢
      first | exact hp | exact hp.symm | linear_combination -hp | linear_combination hp
    · simp [pg4Dot,pg4Vector,pg4Normal] at hp
    · refine ⟨.inr (.inl (z, w)), ?_⟩
      first | rfl | (cases u'; rfl)
    · refine ⟨.inr (.inr (.inl (w))), ?_⟩
      first | rfl | (cases u'; rfl)
    · refine ⟨.inr (.inr (.inr ())), ?_⟩
      first | rfl | (cases u'; rfl)
  · rcases p with ⟨x,y,z,w⟩ | ⟨y,z,w⟩ | ⟨z,w⟩ | w | u'
    · simp [pg4Dot,pg4Vector,pg4Normal] at hp
    · refine ⟨.inl (y, z, w), ?_⟩
      first | rfl | (cases u'; rfl)
    · refine ⟨.inr (.inl (z, w)), ?_⟩
      first | rfl | (cases u'; rfl)
    · refine ⟨.inr (.inr (.inl (w))), ?_⟩
      first | rfl | (cases u'; rfl)
    · refine ⟨.inr (.inr (.inr ())), ?_⟩
      first | rfl | (cases u'; rfl)


end Geometry

section FiniteGeometry
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def pg4Hyperplane (n : PG4Point F) : Finset (PG4Point F) :=
  univ.map ⟨pg4Embed n, pg4Embed_injective n⟩

theorem pg4_mem (n p : PG4Point F) :
    p ∈ pg4Hyperplane n ↔ pg4Dot (pg4Vector p) (pg4Normal n) = 0 := by
  constructor
  · intro hp
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hp
    change pg4Embed n x = p at hx
    rw [← hx]
    exact pg4Embed_incident n x
  · intro hp
    obtain ⟨x,hx⟩ := pg4Embed_surjective n p hp
    exact Finset.mem_map.mpr ⟨x, mem_univ _, hx⟩

theorem pg4Hyperplane_card (q : ℕ) (hq : Fintype.card F = q) (n : PG4Point F) :
    (pg4Hyperplane n).card = k q := by
  rw [pg4Hyperplane, Finset.card_map, Finset.card_univ]
  have h := pgPoint_card (F := F) q hq
  simpa [planeSize, k, r, pow_two] using h

theorem pg4Point_card (q : ℕ) (hq : Fintype.card F = q) :
    Fintype.card (PG4Point F) = v q + 1 := by
  simp [PG4Point, PGPoint, hq, Fintype.card_sum, Fintype.card_prod, v, k, r]
  <;> ring

/-- Four point equations in five coordinates have a common nonzero
    normal by a collision in the map from F⁵ to F⁴. -/
theorem pg4_four_hyperplane (a b c d : PG4Point F) :
    ∃ n : PG4Point F, a ∈ pg4Hyperplane n ∧ b ∈ pg4Hyperplane n ∧
      c ∈ pg4Hyperplane n ∧ d ∈ pg4Hyperplane n := by
  classical
  let f : PG5Tuple F → F × F × F × F :=
    fun x => (pg4Dot (pg4Vector a) x,pg4Dot (pg4Vector b) x,
      pg4Dot (pg4Vector c) x,pg4Dot (pg4Vector d) x)
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hlt : Fintype.card (F × F × F × F) < Fintype.card (PG5Tuple F) := by
    simp only [PG5Tuple, Fintype.card_prod]
    have hp : 0 < Fintype.card F := by omega
    have hbase : Fintype.card F < Fintype.card F * Fintype.card F := by
      simpa using Nat.mul_lt_mul_of_pos_left hq hp
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hbase hp) hp) hp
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
  have hdiff : x-y ≠ (0 : PG5Tuple F) := sub_ne_zero.mpr hne
  obtain ⟨n,s,hs,hnormal⟩ := pg4_normalize (x-y) hdiff
  have ha : pg4Dot (pg4Vector a) (x-y) = 0 := by
    rw [pg4Dot_sub, show pg4Dot (pg4Vector a) x = pg4Dot (pg4Vector a) y from congrArg Prod.fst hxy, sub_self]
  have hb : pg4Dot (pg4Vector b) (x-y) = 0 := by
    rw [pg4Dot_sub, show pg4Dot (pg4Vector b) x = pg4Dot (pg4Vector b) y from congrArg (fun t => t.2.1) hxy, sub_self]
  have hc : pg4Dot (pg4Vector c) (x-y) = 0 := by
    rw [pg4Dot_sub, show pg4Dot (pg4Vector c) x = pg4Dot (pg4Vector c) y from congrArg (fun t => t.2.2.1) hxy, sub_self]
  have hd : pg4Dot (pg4Vector d) (x-y) = 0 := by
    rw [pg4Dot_sub, show pg4Dot (pg4Vector d) x = pg4Dot (pg4Vector d) y from congrArg (fun t => t.2.2.2) hxy, sub_self]
  rw [hnormal, pg4Dot_scale] at ha hb hc hd
  refine ⟨n,(pg4_mem n a).mpr ?_,(pg4_mem n b).mpr ?_,
     (pg4_mem n c).mpr ?_,(pg4_mem n d).mpr ?_⟩
  · exact (mul_eq_zero.mp ha).resolve_left hs
  · exact (mul_eq_zero.mp hb).resolve_left hs
  · exact (mul_eq_zero.mp hc).resolve_left hs
  · exact (mul_eq_zero.mp hd).resolve_left hs

theorem pg4_cover_four (S : Finset (PG4Point F)) (hS : S.card = 4) :
    ∃ n : PG4Point F, S ⊆ pg4Hyperplane n := by
  classical
  let e : Fin 4 ≃ ↥S :=
    (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  obtain ⟨n,h0,h1,h2,h3⟩ := pg4_four_hyperplane
    (e 0).val (e 1).val (e 2).val (e 3).val
  refine ⟨n, ?_⟩
  intro p hp
  obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
  have hval : (e i).val = p := congrArg Subtype.val hi
  rw [← hval]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end FiniteGeometry
#print axioms pg4_normalize
#print axioms pg4Embed_incident
#print axioms pg4Embed_injective
#print axioms pg4Embed_surjective
#print axioms pg4_mem
#print axioms pg4Hyperplane_card
#print axioms pg4Point_card
#print axioms pg4_four_hyperplane
#print axioms pg4_cover_four
end DotLean003
