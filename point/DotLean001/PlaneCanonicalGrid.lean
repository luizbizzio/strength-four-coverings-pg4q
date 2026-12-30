import DotLean001.PlaneCanonicalNormalize
open Finset
namespace DotLean001

theorem gridLabel_diff_groups {g k : Fin 4} {a b : Fin 3} (h : g≠k) :
    gridLabel g a ≠ gridLabel k b := fun he => h ((gridLabel_eq g a k b).mp he).1

theorem gridStar_mem_label (g : Fin 4) (x : Fin 13)
    (hx : x∈gridStar g) (hn : x≠0) : ∃ a, x=gridLabel g a := by
  rcases mem_insert.mp hx with hh|hh
  · exact False.elim (hn hh)
  · obtain ⟨a,ha,he⟩ := mem_image.mp hh
    exact ⟨a,he.symm⟩

theorem gridLine_same_ab {a b c d a' b' c' d' : Fin 3}
    (h : gridLine a b c d=gridLine a' b' c' d') : a=a' ∧ b=b' := by
  constructor
  · have ha := (gridLine_label0 a b c d a).mpr rfl
    rw [h] at ha
    exact (gridLine_label0 a' b' c' d' a).mp ha
  · have hb := (gridLine_label1 a b c d b).mpr rfl
    rw [h] at hb
    exact (gridLine_label1 a' b' c' d' b).mp hb

-- A grid has four parallel classes; the last two are mutually orthogonal
-- Latin squares indexed by the first two classes.
structure PlaneGrid (E : Finset Sig) where
  third : Fin 3 → Fin 3 → Fin 3
  fourth : Fin 3 → Fin 3 → Fin 3
  lines : ∀ a b, gridLine a b (third a b) (fourth a b)∈E
  third_row : ∀ a, Function.Injective (third a)
  third_col : ∀ b, Function.Injective (fun a => third a b)
  fourth_row : ∀ a, Function.Injective (fourth a)
  fourth_col : ∀ b, Function.Injective (fun a => fourth a b)
  ortho : Function.Injective (fun p : Fin 3 × Fin 3 => (third p.1 p.2,fourth p.1 p.2))

theorem plane_grid_line_exists (E : Finset Sig) (h : IsOrderThreePlane E)
    (hstar : ∀ g, gridStar g∈E) (a b : Fin 3) :
    ∃ c d, gridLine a b c d∈E := by
  obtain ⟨A,hA,ha,hb⟩ := h.has_line
    (gridLabel_diff_groups (by decide : (0:Fin 4)≠1) :
      gridLabel 0 a≠gridLabel 1 b)
  have h0 : (0:Fin 13)∉A := by
    intro hh
    have hEq : A=gridStar 0 :=
      h.unique_line hA (hstar 0) (gridLabel_ne_zero 0 a) ha hh
        ((gridLabel_mem_star 0 a 0).mpr rfl) (gridStar_zero 0)
    rw [hEq] at hb
    exact (by decide : (1:Fin 4)≠0) ((gridLabel_mem_star 1 b 0).mp hb)
  have hg (g : Fin 4) : ∃ t, gridLabel g t∈A := by
    obtain ⟨x,hx⟩ := h.meet A hA (gridStar g) (hstar g)
    obtain ⟨hxA,hxS⟩ := mem_inter.mp hx
    have hx0 : x≠0 := fun hEq => h0 (hEq ▸ hxA)
    obtain ⟨t,rfl⟩ := gridStar_mem_label g x hxS hx0
    exact ⟨t,hxA⟩
  obtain ⟨c,hc⟩ := hg 2
  obtain ⟨d,hd⟩ := hg 3
  have hsub : gridLine a b c d⊆A := by
    simp [gridLine,insert_subset_iff,ha,hb,hc,hd]
  have hEq : gridLine a b c d=A :=
    eq_of_subset_of_card_le hsub (by rw [h.line_size A hA,gridLine_size])
  exact ⟨c,d,hEq.symm ▸ hA⟩

theorem plane_grid_exists (E : Finset Sig) (h : IsOrderThreePlane E)
    (hstar : ∀ g, gridStar g∈E) : Nonempty (PlaneGrid E) := by
  classical
  have hEx : ∀ a b, ∃ c d, gridLine a b c d∈E := plane_grid_line_exists E h hstar
  choose c d hcd using hEx
  let L (a b : Fin 3) := gridLine a b (c a b) (d a b)
  have hL (a b : Fin 3) : L a b∈E := hcd a b
  have hl0 (a b : Fin 3) : gridLabel 0 a∈L a b := (gridLine_label0 _ _ _ _ _).mpr rfl
  have hl1 (a b : Fin 3) : gridLabel 1 b∈L a b := (gridLine_label1 _ _ _ _ _).mpr rfl
  have hl2 (a b : Fin 3) : gridLabel 2 (c a b)∈L a b := (gridLine_label2 _ _ _ _ _).mpr rfl
  have hl3 (a b : Fin 3) : gridLabel 3 (d a b)∈L a b := (gridLine_label3 _ _ _ _ _).mpr rfl
  refine ⟨⟨c,d,hcd,?_,?_,?_,?_,?_⟩⟩
  · intro a b b' he
    have hx : gridLabel 2 (c a b)∈L a b' := by rw [he]; exact hl2 a b'
    have hEq := h.unique_line (hL a b) (hL a b')
      (gridLabel_diff_groups (by decide : (0:Fin 4)≠2))
      (hl0 a b) (hl2 a b) (hl0 a b') hx
    exact (gridLine_same_ab hEq).2
  · intro b a a' he
    change c a b=c a' b at he
    have hx : gridLabel 2 (c a b)∈L a' b := by rw [he]; exact hl2 a' b
    have hEq := h.unique_line (hL a b) (hL a' b)
      (gridLabel_diff_groups (by decide : (1:Fin 4)≠2))
      (hl1 a b) (hl2 a b) (hl1 a' b) hx
    exact (gridLine_same_ab hEq).1
  · intro a b b' he
    have hx : gridLabel 3 (d a b)∈L a b' := by rw [he]; exact hl3 a b'
    have hEq := h.unique_line (hL a b) (hL a b')
      (gridLabel_diff_groups (by decide : (0:Fin 4)≠3))
      (hl0 a b) (hl3 a b) (hl0 a b') hx
    exact (gridLine_same_ab hEq).2
  · intro b a a' he
    change d a b=d a' b at he
    have hx : gridLabel 3 (d a b)∈L a' b := by rw [he]; exact hl3 a' b
    have hEq := h.unique_line (hL a b) (hL a' b)
      (gridLabel_diff_groups (by decide : (1:Fin 4)≠3))
      (hl1 a b) (hl3 a b) (hl1 a' b) hx
    exact (gridLine_same_ab hEq).1
  · rintro ⟨a,b⟩ ⟨a',b'⟩ he
    have hc : c a b=c a' b' := congrArg Prod.fst he
    have hd : d a b=d a' b' := congrArg Prod.snd he
    have hx : gridLabel 2 (c a b)∈L a' b' := by rw [hc]; exact hl2 a' b'
    have hy : gridLabel 3 (d a b)∈L a' b' := by rw [hd]; exact hl3 a' b'
    have hEq := h.unique_line (hL a b) (hL a' b')
      (gridLabel_diff_groups (by decide : (2:Fin 4)≠3))
      (hl2 a b) (hl3 a b) hx hy
    have hp := gridLine_same_ab hEq
    exact Prod.ext hp.1 hp.2

#print axioms plane_grid_line_exists
#print axioms plane_grid_exists
end DotLean001
