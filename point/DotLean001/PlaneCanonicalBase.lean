import DotLean001.PlaneFourSet
import DotLean001.PlaneFacts
import DotLean001.RelabelLocal
open Finset
namespace DotLean001

-- The actual plane assumptions supplied by FractionalSupport/PlaneRigidity.
structure IsOrderThreePlane (E : Finset Sig) : Prop where
  card_eq : E.card = 13
  line_size : ∀ A∈E, A.card = 4
  degree : ∀ v : Fin 13, supportDegree E v = 4
  meet : ∀ A∈E, ∀ B∈E, (A∩B).Nonempty

theorem IsOrderThreePlane.inter_card {E : Finset Sig}
    (h : IsOrderThreePlane E) {A B : Sig} (hA : A∈E) (hB : B∈E)
    (hne : A≠B) : (A∩B).card = 1 :=
  linear_plane_intersections E h.card_eq h.line_size h.degree h.meet A B hA hB hne

theorem IsOrderThreePlane.has_line {E : Finset Sig}
    (h : IsOrderThreePlane E) {x y : Fin 13} (hne : x≠y) :
    ∃ A∈E, x∈A ∧ y∈A := by
  have hp : ({x,y} : Sig) ∈ (univ : Sig).powersetCard 2 := by
    simp [mem_powersetCard,hne]
  rw [←all_label_pairs E h.card_eq h.line_size h.degree h.meet] at hp
  obtain ⟨A,hA,hpA⟩ := mem_biUnion.mp hp
  have hs := (mem_powersetCard.mp hpA).1
  exact ⟨A,hA,hs (by simp),hs (by simp)⟩

theorem IsOrderThreePlane.unique_line {E : Finset Sig}
    (h : IsOrderThreePlane E) {A B : Sig} (hA : A∈E) (hB : B∈E)
    {x y : Fin 13} (hne : x≠y) (hxA : x∈A) (hyA : y∈A)
    (hxB : x∈B) (hyB : y∈B) : A=B := by
  by_contra hn
  have hi := h.inter_card hA hB hn
  have hsub : ({x,y} : Sig) ⊆ A∩B := by
    simp [insert_subset_iff,hxA,hyA,hxB,hyB]
  have hc := card_le_card hsub
  simp [hne,hi] at hc

def gridLabel (g : Fin 4) (a : Fin 3) : Fin 13 :=
  ⟨1+3*g.val+a.val,by omega⟩

def toGrid (p : Fin 13) : Option (Fin 4 × Fin 3) :=
  if h : p.val=0 then none else some
    (⟨(p.val-1)/3,by omega⟩,⟨(p.val-1)%3,by omega⟩)

def fromGrid : Option (Fin 4 × Fin 3) → Fin 13
  | none => 0
  | some (g,a) => gridLabel g a

def gridCoord : Fin 13 ≃ Option (Fin 4 × Fin 3) :=
  ⟨toGrid,fromGrid,by decide,by decide⟩

theorem gridCoord_zero : gridCoord 0 = none := by decide
theorem gridCoord_label : ∀ g a, gridCoord (gridLabel g a)=some (g,a) := by decide
theorem gridLabel_ne_zero : ∀ g a, gridLabel g a ≠ 0 := by decide
theorem gridLabel_eq : ∀ g a h b, gridLabel g a = gridLabel h b ↔ g=h ∧ a=b := by decide

def gridStar (g : Fin 4) : Sig :=
  insert 0 ((univ : Finset (Fin 3)).image (gridLabel g))

def gridLine (a b c d : Fin 3) : Sig :=
  {gridLabel 0 a,gridLabel 1 b,gridLabel 2 c,gridLabel 3 d}

theorem gridStar_size : ∀ g, (gridStar g).card=4 := by decide
theorem gridStar_ne : ∀ g h : Fin 4, g≠h → gridStar g≠gridStar h := by decide
theorem gridStar_zero : ∀ g, 0∈gridStar g := by decide
theorem gridLabel_mem_star : ∀ g a h, gridLabel g a∈gridStar h ↔ g=h := by decide
theorem gridLine_size : ∀ a b c d, (gridLine a b c d).card=4 := by decide
theorem gridLine_label0 : ∀ a b c d x, gridLabel 0 x∈gridLine a b c d ↔ x=a := by decide
theorem gridLine_label1 : ∀ a b c d x, gridLabel 1 x∈gridLine a b c d ↔ x=b := by decide
theorem gridLine_label2 : ∀ a b c d x, gridLabel 2 x∈gridLine a b c d ↔ x=c := by decide
theorem gridLine_label3 : ∀ a b c d x, gridLabel 3 x∈gridLine a b c d ↔ x=d := by decide
theorem gridLine_nonzero : ∀ a b c d, 0∉gridLine a b c d := by decide

#print axioms IsOrderThreePlane.unique_line
#print axioms gridCoord_label
#print axioms gridLine_size
end DotLean001
