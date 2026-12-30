import DotLean001.PlaneCanonicalBase
import DotLean001.RelabelInvariance
open Finset
namespace DotLean001

def relabelPlane (e : Fin 13 ≃ Fin 13) (E : Finset Sig) : Finset Sig :=
  E.image (relabelSig e)

theorem relabelSig_injective (e : Fin 13 ≃ Fin 13) : Function.Injective (relabelSig e) := by
  intro A B he
  ext x
  rw [←relabel_mem e A x,←relabel_mem e B x,he]

theorem relabelSig_inverse (e : Fin 13 ≃ Fin 13) (A : Sig) :
    relabelSig e.symm (relabelSig e A) = A := by
  simpa only [Equiv.symm_symm] using relabel_inverse e.symm A

theorem relabelSig_comp (e f : Fin 13 ≃ Fin 13) (A : Sig) :
    relabelSig f (relabelSig e A) = relabelSig (e.trans f) A := by
  ext x
  obtain ⟨y,rfl⟩ := (e.trans f).surjective x
  change f (e y) ∈ relabelSig f (relabelSig e A) ↔
    (e.trans f) y ∈ relabelSig (e.trans f) A
  rw [relabel_mem f,relabel_mem e,relabel_mem]

theorem relabelPlane_inverse (e : Fin 13 ≃ Fin 13) (E : Finset Sig) :
    relabelPlane e.symm (relabelPlane e E)=E := by
  unfold relabelPlane
  rw [image_image]
  simp [Function.comp_def,relabelSig_inverse]

theorem relabelPlane_comp (e f : Fin 13 ≃ Fin 13) (E : Finset Sig) :
    relabelPlane f (relabelPlane e E)=relabelPlane (e.trans f) E := by
  unfold relabelPlane
  rw [image_image]
  simp [Function.comp_def,relabelSig_comp]

theorem IsOrderThreePlane.relabel {E : Finset Sig} (h : IsOrderThreePlane E)
    (e : Fin 13 ≃ Fin 13) : IsOrderThreePlane (relabelPlane e E) := by
  refine ⟨?_,?_,?_,?_⟩
  · change (E.image (relabelSig e)).card=13
    rw [card_image_of_injective _ (relabelSig_injective e),h.card_eq]
  · intro A hA
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
    simpa [relabel_card] using h.line_size L hL
  · intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    have hf : (relabelPlane e E).filter (fun L => e x∈L) =
        (E.filter (fun L => x∈L)).image (relabelSig e) := by
      ext A
      constructor
      · intro hA
        obtain ⟨hA,hx⟩ := mem_filter.mp hA
        obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
        exact mem_image.mpr ⟨L,mem_filter.mpr ⟨hL,(relabel_mem e L x).mp hx⟩,rfl⟩
      · intro hA
        obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hL).1,
          (relabel_mem e L x).mpr (mem_filter.mp hL).2⟩
    unfold supportDegree
    rw [hf,card_image_of_injective _ (relabelSig_injective e)]
    exact h.degree x
  · intro A hA B hB
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hB
    obtain ⟨x,hx⟩ := h.meet L hL M hM
    exact ⟨e x,mem_inter.mpr ⟨(relabel_mem e L x).mpr (mem_inter.mp hx).1,
      (relabel_mem e M x).mpr (mem_inter.mp hx).2⟩⟩

-- Normalize the four lines through point 0. Each has three other points.
theorem plane_star_normalization (E : Finset Sig) (h : IsOrderThreePlane E) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ g, gridStar g∈relabelPlane e E := by
  classical
  let U := E.filter (fun L => (0 : Fin 13) ∈ L)
  have hU : U.card=4 := h.degree 0
  let u : Fin 4 ≃ ↥U := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,hU])
  have huE (g : Fin 4) : (u g : Sig) ∈ E :=
    (mem_filter.mp (u g).property).1
  have hu0 (g : Fin 4) : (0 : Fin 13) ∈ (u g : Sig) :=
    (mem_filter.mp (u g).property).2
  let V (g : Fin 4) := (u g : Sig).erase 0
  have hV (g : Fin 4) : (V g).card=3 := by
    dsimp [V]
    rw [card_erase_of_mem (hu0 g),h.line_size _ (huE g)]
  let v (g : Fin 4) : Fin 3 ≃ ↥(V g) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hV g])
  have hv0 (g : Fin 4) (a : Fin 3) : (v g a : Fin 13) ≠ 0 :=
    (mem_erase.mp (v g a).property).1
  have hvU (g : Fin 4) (a : Fin 3) : (v g a : Fin 13) ∈ (u g : Sig) :=
    (mem_erase.mp (v g a).property).2
  let f : Option (Fin 4 × Fin 3) → Fin 13 :=
    fun x => match x with
    | none => 0
    | some (g,a) => (v g a : Fin 13)
  have hf : Function.Injective f := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        rcases y with ⟨g,a⟩
        exact False.elim (hv0 g a he.symm)
    | some x =>
      rcases x with ⟨g,a⟩
      cases y with
      | none => exact False.elim (hv0 g a he)
      | some y =>
        rcases y with ⟨k,b⟩
        change (v g a : Fin 13) = (v k b : Fin 13) at he
        have hline : (u g : Sig)=(u k : Sig) :=
          h.unique_line (huE g) (huE k) (hv0 g a)
            (hvU g a) (hu0 g) (he.symm ▸ hvU k b) (hu0 k)
        have hg : g=k := u.injective (Subtype.ext hline)
        subst k
        have ha : a=b := (v g).injective (Subtype.ext he)
        subst b
        rfl
  let F : Fin 13 → Fin 13 := f ∘ gridCoord
  have hF : Function.Injective F := hf.comp gridCoord.injective
  let e : Fin 13 ≃ Fin 13 :=
    Equiv.ofBijective F ⟨hF,Finite.surjective_of_injective hF⟩
  have he0 : e 0=0 := by
    change f (gridCoord 0)=0
    rw [gridCoord_zero] <;> rfl
  have heG (g : Fin 4) (a : Fin 3) : e (gridLabel g a)=(v g a : Fin 13) := by
    change f (gridCoord (gridLabel g a))=_
    rw [gridCoord_label] <;> rfl
  have heStar (g : Fin 4) : relabelSig e (gridStar g)=(u g : Sig) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      rcases mem_insert.mp hy with rfl|hy
      · change e 0∈(u g : Sig)
        rw [he0]
        exact hu0 g
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
        change e (gridLabel g a)∈(u g : Sig)
        rw [heG]
        exact hvU g a
    · intro hx
      by_cases h0 : x=0
      · subst x
        rw [←he0]
        exact (relabel_mem e _ _).mpr (gridStar_zero g)
      · have hxV : x∈V g := mem_erase.mpr ⟨h0,hx⟩
        obtain ⟨a,ha⟩ := (v g).surjective ⟨x,hxV⟩
        have ha' : e (gridLabel g a)=x := by
          rw [heG,ha]
        rw [←ha']
        exact (relabel_mem e _ _).mpr ((gridLabel_mem_star g a g).mpr rfl)
  refine ⟨e.symm,?_⟩
  intro g
  have hh : relabelSig e.symm (u g : Sig)=gridStar g := by
    rw [←heStar,relabelSig_inverse]
  exact mem_image.mpr ⟨u g,huE g,hh⟩

#print axioms IsOrderThreePlane.relabel
#print axioms plane_star_normalization
end DotLean001
