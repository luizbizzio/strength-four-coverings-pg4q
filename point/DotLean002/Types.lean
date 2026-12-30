import Mathlib
open Finset
namespace DotLean002

def planeSize (q : ℕ) : ℕ := q*q+q+1

structure Link (q m : ℕ) (P I : Type*) [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] where
  sets : I → Finset P
  point_card : Fintype.card P = planeSize q
  index_card : Fintype.card I + 1 = m * planeSize q
  size_min : ∀ i, q+1 ≤ (sets i).card
  intersect : ∀ i j, i ≠ j → (sets i ∩ sets j).Nonempty
  degree : ∀ p : P, (univ.filter fun i => p ∈ sets i).card = m*(q+1)

namespace Link
variable {q m : ℕ} {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
def cleanIdx (L : Link q m P I) : Finset I := univ.filter fun i => (L.sets i).card = q+1
def dirtyIdx (L : Link q m P I) : Finset I := univ.filter fun i => q+1 < (L.sets i).card
def cleanTypes (L : Link q m P I) : Finset (Finset P) := L.cleanIdx.image L.sets
def multiplicity (L : Link q m P I) (T : Finset P) : ℕ :=
  (L.cleanIdx.filter fun i => L.sets i = T).card
end Link

structure Plane (q : ℕ) (P : Type*) [Fintype P] [DecidableEq P] where
  lines : Finset (Finset P)
  point_card : Fintype.card P = planeSize q
  line_card : lines.card = planeSize q
  size : ∀ L ∈ lines, L.card = q+1
  meet : ∀ L ∈ lines, ∀ M ∈ lines, L ≠ M → (L ∩ M).card = 1
  join : ∀ x y : P, x ≠ y → ∃! L : Finset P, L ∈ lines ∧ x ∈ L ∧ y ∈ L
  degree : ∀ p : P, (lines.filter fun L => p ∈ L).card = q+1

/-- Classification conclusion for one link. Explicit assumptions are not accepted as proof. -/
def CleanPlane {q m : ℕ} {P I : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] (L : Link q m P I) : Prop :=
  ∃ plane : Plane q P, L.cleanTypes ⊆ plane.lines ∧
    (∀ T ∈ plane.lines, L.multiplicity T ≤ m) ∧
    (∑ T ∈ plane.lines, (m - L.multiplicity T)) ≤ q+2

#print axioms planeSize
end DotLean002
