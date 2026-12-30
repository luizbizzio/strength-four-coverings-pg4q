import DotLean001.PlaneCanonicalLatin
open Finset
namespace DotLean001

def gridOptionPerm (p : Fin 4 → (Fin 3 ≃ Fin 3)) :
    Option (Fin 4 × Fin 3) ≃ Option (Fin 4 × Fin 3) where
  toFun := Option.map (fun q => (q.1,p q.1 q.2))
  invFun := Option.map (fun q => (q.1,(p q.1).symm q.2))
  left_inv := by
    intro x
    cases x with
    | none => rfl
    | some x =>
      rcases x with ⟨g,a⟩
      change some (g,(p g).symm (p g a))=some (g,a)
      simp
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some x =>
      rcases x with ⟨g,a⟩
      change some (g,p g ((p g).symm a))=some (g,a)
      simp

def gridAction (p : Fin 4 → (Fin 3 ≃ Fin 3)) : Fin 13 ≃ Fin 13 :=
  gridCoord.trans ((gridOptionPerm p).trans gridCoord.symm)

theorem gridAction_zero (p : Fin 4 → (Fin 3 ≃ Fin 3)) :
    gridAction p 0=0 := by
  change gridCoord.symm (gridOptionPerm p (gridCoord 0))=0
  rw [gridCoord_zero] <;> rfl

theorem gridAction_label (p : Fin 4 → (Fin 3 ≃ Fin 3)) (g : Fin 4) (a : Fin 3) :
    gridAction p (gridLabel g a)=gridLabel g (p g a) := by
  change gridCoord.symm (gridOptionPerm p (gridCoord (gridLabel g a)))=_
  rw [gridCoord_label] <;> rfl

theorem gridAction_star (p : Fin 4 → (Fin 3 ≃ Fin 3)) (g : Fin 4) :
    relabelSig (gridAction p) (gridStar g)=gridStar g := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    rcases mem_insert.mp hy with rfl|hy
    · change gridAction p 0 ∈ gridStar g
      rw [gridAction_zero]
      exact gridStar_zero g
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      change gridAction p (gridLabel g a) ∈ gridStar g
      rw [gridAction_label]
      exact (gridLabel_mem_star g (p g a) g).mpr rfl
  · rw [relabel_card]

theorem gridAction_line (p : Fin 4 → (Fin 3 ≃ Fin 3)) (a b c d : Fin 3) :
    relabelSig (gridAction p) (gridLine a b c d)=
      gridLine (p 0 a) (p 1 b) (p 2 c) (p 3 d) := by
  simp [gridLine,relabelSig,gridAction_label]

def reverseRowFn : Fin 3 → Fin 3 := ![0,2,1]
def reverseRow : Fin 3 ≃ Fin 3 := ⟨reverseRowFn,reverseRowFn,by decide,by decide⟩

theorem reverseRow_switch : ∀ a b,
    cycleMinus (reverseRow a) b=cyclePlus a b ∧
    cyclePlus (reverseRow a) b=cycleMinus a b := by decide

-- A kernel-checked identity between 13 explicit lines, independent of any
-- proposed enumeration or external certificate.
theorem canonical_grid_decomposition :
    planeSet = ((univ : Finset (Fin 4)).image gridStar) ∪
      ((univ : Finset (Fin 3 × Fin 3)).image (fun q =>
        gridLine q.1 q.2 (cyclePlus q.1 q.2) (cycleMinus q.1 q.2))) := by decide

theorem plane_normalized_canonical (E : Finset Sig) (h : IsOrderThreePlane E)
    (hstar : ∀ g, gridStar g∈E) : ∃ e : Fin 13 ≃ Fin 13, relabelPlane e planeSet=E := by
  classical
  obtain ⟨G⟩ := plane_grid_exists E h hstar
  obtain ⟨u,v,hnorm⟩ := grid_latin_normal_forms G
  have hr : ∃ r : Fin 3 ≃ Fin 3,
      (∀ a b, G.third (r a) b=u (cyclePlus a b)) ∧
      (∀ a b, G.fourth (r a) b=v (cycleMinus a b)) := by
    rcases hnorm with ⟨hC,hD⟩|⟨hC,hD⟩
    · exact ⟨Equiv.refl _,hC,hD⟩
    · refine ⟨reverseRow,?_,?_⟩
      · intro a b
        rw [hC,(reverseRow_switch a b).1]
      · intro a b
        rw [hD,(reverseRow_switch a b).2]
  obtain ⟨r,hrC,hrD⟩ := hr
  let p (g : Fin 4) : Fin 3 ≃ Fin 3 :=
    if g=0 then r else if g=1 then Equiv.refl _ else if g=2 then u else v
  have hp0 : p 0=r := by simp [p]
  have hp1 : p 1=Equiv.refl _ := by simp [p]
  have hp2 : p 2=u := by simp [p]
  have hp3 : p 3=v := by simp [p]
  have hgl (a b : Fin 3) :
      relabelSig (gridAction p) (gridLine a b (cyclePlus a b) (cycleMinus a b))∈E := by
    rw [gridAction_line,hp0,hp1,hp2,hp3]
    change gridLine (r a) b (u (cyclePlus a b)) (v (cycleMinus a b))∈E
    rw [←hrC a b,←hrD a b]
    exact G.lines (r a) b
  refine ⟨gridAction p,eq_of_subset_of_card_le ?_ ?_⟩
  · intro A hA
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
    rw [canonical_grid_decomposition] at hL
    rcases mem_union.mp hL with hL|hL
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hL
      rw [gridAction_star]
      exact hstar g
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hL
      exact hgl q.1 q.2
  · change E.card≤(planeSet.image (relabelSig (gridAction p))).card
    rw [card_image_of_injective _ (relabelSig_injective _),h.card_eq,plane_count]

-- Main result: arbitrary actual order-three plane is identified with the
-- precise canonical plane used in the already verified finite classification.
theorem order_three_plane_canonical (E : Finset Sig) (h : IsOrderThreePlane E) :
    ∃ e : Fin 13 ≃ Fin 13, relabelPlane e E=planeSet := by
  obtain ⟨e,hstar⟩ := plane_star_normalization E h
  obtain ⟨f,hf⟩ := plane_normalized_canonical (relabelPlane e E) (h.relabel e) hstar
  refine ⟨e.trans f.symm,?_⟩
  rw [←relabelPlane_comp,←hf,relabelPlane_inverse]

-- Move a blocking signature from the actual plane to the canonical finite
-- search domain, with its exact cardinality and intersection property intact.
theorem canonical_blocking_transfer (E : Finset Sig) (e : Fin 13 ≃ Fin 13)
    (he : relabelPlane e E=planeSet) (g : Nat) (S : Sig)
    (hcard : S.card=4+g) (hmeet : ∀ L∈E, (L∩S).Nonempty) :
    relabelSig e S∈typedChoices g := by
  refine (typedChoices_iff g _).mpr ⟨by rw [relabel_card,hcard],?_⟩
  intro L hL
  rw [←he] at hL
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hL
  obtain ⟨x,hx⟩ := hmeet A hA
  exact ⟨e x,mem_inter.mpr ⟨(relabel_mem e A x).mpr (mem_inter.mp hx).1,
      (relabel_mem e S x).mpr (mem_inter.mp hx).2⟩⟩

#print axioms canonical_grid_decomposition
#print axioms order_three_plane_canonical
#print axioms canonical_blocking_transfer
end DotLean001
