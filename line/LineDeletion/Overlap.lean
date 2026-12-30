/-
Original version: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

This version, for every selected point with a positive omission:
James Sealtiel, drafted with ChatGPT.
Count all omitted indices at once. The point w need not minimize the omission.
The original minimum-choice API is preserved for Transfers.lean.
-/
import LineDeletion.SourcePlane

set_option linter.unusedSectionVars false

namespace LineDeletion

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The situation in the proof by contradiction: the pair `xw` is tight, and `i` is a block through
`xy` that does not contain `w`. -/
structure Ovl (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) (S : Finset X) (w : X) (i : Finset X) :
    Prop where
  cfg : Cfg q 𝓑
  sel : Sel q 𝓑 x y S
  small : #(TT q 𝓑 x y S) + XX q 𝓑 x y S < (q : ℤ) ^ 2 - 1
  mem : w ∈ S
  pos : 0 < om q 𝓑 x y w
  tight : f q 𝓑 x w = 0
  hi : i ∈ Q 𝓑 x y
  hwi : w ∉ i

/-- The lines through `i` on which every other block contains `w`. -/
def elig (q : ℕ) (𝓑 : Finset (Finset X)) (x y w : X) (i : Finset X) :
    Finset (Finset (Finset X)) :=
  {L ∈ LL q 𝓑 x y | i ∈ L ∧ ∀ B ∈ L, B ≠ i → w ∈ B}

namespace Ovl

open Cfg (cnt_om XX_nonneg)

variable {q : ℕ} {𝓑 : Finset (Finset X)} {x y w : X} {S i : Finset X}

lemma x_ne (o : Ovl q 𝓑 x y S w i) : x ≠ w := by
  rintro rfl
  have := o.pos
  rw [Cfg.om_left o.sel.tight] at this
  exact lt_irrefl _ this

lemma y_ne (o : Ovl q 𝓑 x y S w i) : y ≠ w := by
  rintro rfl
  have := o.pos
  rw [Cfg.om_right o.sel.tight] at this
  exact lt_irrefl _ this

lemma card_I (o : Ovl q 𝓑 x y S w i) : (#(Q 𝓑 x y) : ℤ) = q ^ 2 + q + 1 := by
  have := o.sel.tight; unfold f at this; linarith

lemma card_R (o : Ovl q 𝓑 x y S w i) : (#(Q 𝓑 x w) : ℤ) = q ^ 2 + q + 1 := by
  have := o.tight; unfold f at this; linarith

/-- In the second link a point loses at most `h` blocks. -/
lemma gR_ge (o : Ovl q 𝓑 x y S w i) (z : X) :
    q ^ 2 - om q 𝓑 x y z - om q 𝓑 x y w ≤ g q 𝓑 x w z := by
  have h1 := cnt_om q 𝓑 x y z
  have h2 := cnt_om q 𝓑 x y w
  have h3 := o.card_I
  -- the blocks through `x`, `y`, `z`, `w`
  have h4 := card_union_add_card_inter (sg 𝓑 x y z) (sg 𝓑 x y w)
  have h5 := card_le_card (union_subset (sg_sub 𝓑 x y z) (sg_sub 𝓑 x y w))
  have h6 : #(sg 𝓑 x y z ∩ sg 𝓑 x y w) ≤ cnt (Q 𝓑 x w) z := by
    refine card_le_card fun B hB => ?_
    rw [mem_inter, mem_sg, mem_sg, mem_Q] at hB
    exact mem_filter.2 ⟨mem_Q.2 ⟨hB.1.1.1, hB.1.1.2.1, hB.2.2⟩, hB.1.2⟩
  rw [card_sg, card_sg] at h4
  unfold g
  have h4' : (#(sg 𝓑 x y z ∪ sg 𝓑 x y w) : ℤ) + #(sg 𝓑 x y z ∩ sg 𝓑 x y w)
      = cnt (Q 𝓑 x y) z + cnt (Q 𝓑 x y) w := by exact_mod_cast h4
  have h5' : (#(sg 𝓑 x y z ∪ sg 𝓑 x y w) : ℤ) ≤ #(Q 𝓑 x y) := by exact_mod_cast h5
  have h6' : (#(sg 𝓑 x y z ∩ sg 𝓑 x y w) : ℤ) ≤ cnt (Q 𝓑 x w) z := by exact_mod_cast h6
  linarith

/-- The budget (7): outside `S` the excess in the second link is at most
`H = q + X + (l - 3) h`. -/
lemma budget (o : Ovl q 𝓑 x y S w i) {P : Finset X} (hP : Disjoint P S) :
    ∑ z ∈ P, g q 𝓑 x w z ≤ q + XX q 𝓑 x y S + (q - 2) * om q 𝓑 x y w := by
  have h1 := o.cfg.sum_g x w
  rw [o.tight, ← sum_add_sum_compl S] at h1
  have h2 : ∑ z ∈ P, g q 𝓑 x w z ≤ ∑ z ∈ Sᶜ, g q 𝓑 x w z :=
    sum_le_sum_of_subset_of_nonneg
      (fun z hz => mem_compl.2 (disjoint_left.1 hP hz)) fun z _ _ => o.cfg.g_nonneg o.x_ne z
  have h3 : ∑ z ∈ S, (((q : ℤ) ^ 2 - om q 𝓑 x y z - om q 𝓑 x y w)
      + ((if z = x then om q 𝓑 x y w else 0) + if z = w then 2 * om q 𝓑 x y w else 0))
      ≤ ∑ z ∈ S, g q 𝓑 x w z := by
    refine sum_le_sum fun z _ => ?_
    by_cases hzx : z = x
    · subst hzx
      rw [ite_eq_left rfl, ite_eq_right o.x_ne, g_left, o.tight, Cfg.om_left o.sel.tight]
      linarith
    · by_cases hzw : z = w
      · subst hzw
        rw [ite_eq_right hzx, ite_eq_left rfl, g_right, o.tight]; linarith
      · rw [ite_eq_right hzx, ite_eq_right hzw]
        have := o.gR_ge z
        linarith
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    ite_eq_left o.sel.left, ite_eq_left o.mem, sum_const, sum_const, o.sel.card, nsmul_eq_mul,
    nsmul_eq_mul] at h3
  change _ - XX q 𝓑 x y S - _ + _ ≤ _ at h3
  push_cast at h3
  linarith

/-- At least `l - h + 1` lines through `i` are eligible. -/
lemma card_elig (o : Ovl q 𝓑 x y S w i) :
    (q : ℤ) + 2 - om q 𝓑 x y w ≤ #(elig q 𝓑 x y w i) := by
  have hP := o.cfg.src_plane o.sel o.small
  have h1 := hP.deg i o.hi
  have h2 := card_filter_add_card_filter_not (s := {L ∈ LL q 𝓑 x y | i ∈ L})
    fun L => ∀ B ∈ L, B ≠ i → w ∈ B
  rw [filter_filter, filter_filter, h1] at h2
  -- the other lines contain a second block without `w`
  have h3 : #{L ∈ LL q 𝓑 x y | i ∈ L ∧ ¬ ∀ B ∈ L, B ≠ i → w ∈ B}
      ≤ #((Q 𝓑 x y \ sg 𝓑 x y w).erase i) := by
    have hch : ∀ L ∈ ({L ∈ LL q 𝓑 x y | i ∈ L ∧ ¬ ∀ B ∈ L, B ≠ i → w ∈ B} :
        Finset (Finset (Finset X))), ∃ B, B ∈ L ∧ B ≠ i ∧ w ∉ B := by
      intro L hL
      have := (mem_filter.1 hL).2.2
      push Not at this
      exact this
    choose! φ hφ using hch
    refine card_le_card_of_injOn φ (fun L hL => ?_) fun L hL M hM hLM => ?_
    · obtain ⟨a1, a2, a3⟩ := hφ L hL
      have a4 := Cfg.LL_sub (mem_filter.1 hL).1 a1
      exact mem_erase.2 ⟨a2, mem_sdiff.2 ⟨a4, fun h => a3 (mem_sg.1 h).2⟩⟩
    · obtain ⟨a1, a2, a3⟩ := hφ L hL
      obtain ⟨b1, b2, b3⟩ := hφ M hM
      by_contra hne
      have c1 := hP.meet L (mem_filter.1 hL).1 M (mem_filter.1 hM).1 hne
      exact a2 (card_le_one.1 c1.le (φ L) (mem_inter.2 ⟨a1, hLM ▸ b1⟩) i
        (mem_inter.2 ⟨(mem_filter.1 hL).2.1, (mem_filter.1 hM).2.1⟩))
  have h4 : i ∈ Q 𝓑 x y \ sg 𝓑 x y w :=
    mem_sdiff.2 ⟨o.hi, fun h => o.hwi (mem_sg.1 h).2⟩
  have h5 := card_erase_add_one h4
  have h6 := card_sdiff_add_card_eq_card (sg_sub 𝓑 x y w)
  rw [card_sg] at h6
  have h7 := cnt_om q 𝓑 x y w
  have h8 := o.card_I
  unfold elig
  omega

/-- For a short point on an eligible line, the excess in the second link is the number of its
blocks outside `I`, minus one. -/
lemma gR_eq (o : Ovl q 𝓑 x y S w i) {L : Finset (Finset X)} (hL : L ∈ elig q 𝓑 x y w i) {z : X}
    (hz : z ∈ on q 𝓑 x y L) :
    g q 𝓑 x w z = #{B ∈ Q 𝓑 x w | y ∉ B ∧ z ∈ B} - 1 := by
  obtain ⟨hz, hzL⟩ := mem_filter.1 hz
  obtain ⟨hLL, hiL, hLe⟩ := mem_filter.1 hL
  have h1 := card_filter_add_card_filter_not (s := {B ∈ Q 𝓑 x w | z ∈ B}) fun B => y ∈ B
  rw [filter_filter, filter_filter] at h1
  have h2 : ({B ∈ Q 𝓑 x w | z ∈ B ∧ y ∈ B} : Finset (Finset X)) = L.erase i := by
    ext B
    rw [mem_erase, mem_filter, mem_Q, ← hzL, mem_sg, mem_Q]
    constructor
    · rintro ⟨⟨a1, a2, a3⟩, a4, a5⟩
      exact ⟨fun h => o.hwi (h ▸ a3), ⟨a1, a2, a5⟩, a4⟩
    · rintro ⟨a1, ⟨a2, a3, a4⟩, a5⟩
      exact ⟨⟨a2, a3, hLe B (hzL ▸ mem_sg.2 ⟨mem_Q.2 ⟨a2, a3, a4⟩, a5⟩) a1⟩, a5, a4⟩
  have h3 := card_erase_add_one hiL
  rw [Cfg.LL_card hLL] at h3
  have h4 : ({B ∈ Q 𝓑 x w | y ∉ B ∧ z ∈ B} : Finset (Finset X))
      = {B ∈ Q 𝓑 x w | z ∈ B ∧ ¬ y ∈ B} := by
    ext B; simp only [mem_filter]; tauto
  rw [h2] at h1
  rw [h4]
  unfold g cnt
  omega

/-- A witness on an eligible line `L` has only one block `j` outside `I`, and `j` contains every
short point on every other line through `i`. -/
lemma witness (o : Ovl q 𝓑 x y S w i) {L : Finset (Finset X)} (hL : L ∈ elig q 𝓑 x y w i) {z : X}
    (hz : z ∈ on q 𝓑 x y L) (hz0 : g q 𝓑 x w z = 0) :
    ∃ j ∈ Q 𝓑 x w, y ∉ j ∧ z ∈ j ∧ (∀ B ∈ Q 𝓑 x w, y ∉ B → z ∈ B → B = j) ∧
      ∀ u ∈ ZZ q 𝓑 x y, u ∈ i → sg 𝓑 x y u ≠ L → u ∈ j := by
  have h1 := o.gR_eq hL hz
  rw [hz0] at h1
  obtain ⟨j, hj⟩ := card_eq_one.1
    (show #{B ∈ Q 𝓑 x w | y ∉ B ∧ z ∈ B} = 1 by omega)
  have hjm : j ∈ ({B ∈ Q 𝓑 x w | y ∉ B ∧ z ∈ B} : Finset (Finset X)) := by
    rw [hj]; exact mem_singleton_self j
  obtain ⟨j1, j2, j3⟩ := mem_filter.1 hjm
  have huniq : ∀ B ∈ Q 𝓑 x w, y ∉ B → z ∈ B → B = j := fun B a1 a2 a3 => by
    have : B ∈ ({B ∈ Q 𝓑 x w | y ∉ B ∧ z ∈ B} : Finset (Finset X)) :=
      mem_filter.2 ⟨a1, a2, a3⟩
    rw [hj] at this; exact mem_singleton.1 this
  refine ⟨j, j1, j2, j3, huniq, fun u hu hui huL => ?_⟩
  obtain ⟨B, hB, hx, hw, hzB, huB⟩ := o.cfg.cover4 x w z u
  by_cases hy : y ∈ B
  · -- then `B = i`
    exfalso
    obtain ⟨hz, hzL⟩ := mem_filter.1 hz
    obtain ⟨hLL, hiL, -⟩ := mem_filter.1 hL
    have hBI : B ∈ Q 𝓑 x y := mem_Q.2 ⟨hB, hx, hy⟩
    have h2 := (o.cfg.src_plane o.sel o.small).meet L hLL _ (mem_image_of_mem _ hu) huL.symm
    have h3 := card_le_one.1 h2.le B
      (mem_inter.2 ⟨hzL ▸ mem_sg.2 ⟨hBI, hzB⟩, mem_sg.2 ⟨hBI, huB⟩⟩) i
      (mem_inter.2 ⟨hiL, mem_sg.2 ⟨o.hi, hui⟩⟩)
    exact o.hwi (h3 ▸ hw)
  · exact huniq B (mem_Q.2 ⟨hB, hx, hw⟩) hy hzB ▸ huB

/-- The number of short points in the block `i`. -/
lemma short_in (o : Ovl q 𝓑 x y S w i) :
    (q : ℤ) ^ 3 + q ^ 2 - 1 - #(TT q 𝓑 x y S) ≤ #(ZZ q 𝓑 x y ∩ i) := by
  have h0 := XX_nonneg o.sel
  have hX : XX q 𝓑 x y S < q ^ 2 := by
    have := o.small
    have : (0 : ℤ) ≤ #(TT q 𝓑 x y S) := by positivity
    linarith
  have h1 := o.cfg.sum_split o.sel hX fun u => if u ∈ i then 1 else 0
  simp only [sum_boole, filter_mem_eq_inter, univ_inter] at h1
  have h2 := o.cfg.sizez (mem_Q.1 o.hi).1
  have h3 : (#(S ∩ i) : ℤ) ≤ q + 1 := by
    have := card_le_card (inter_subset_left : S ∩ i ⊆ S)
    rw [o.sel.card] at this; exact_mod_cast this
  have h4 : (#(TT q 𝓑 x y S ∩ i) : ℤ) ≤ #(TT q 𝓑 x y S) := by
    exact_mod_cast card_le_card inter_subset_left
  linarith

/-- The points `x` and those of `P` lie in `i` and in `j`, so `#P + 1 ≤ 2 n - 1`. -/
lemma common_le (o : Ovl q 𝓑 x y S w i) {j : Finset X} (hj : j ∈ Q 𝓑 x w) (hyj : y ∉ j)
    {P : Finset X} (hPZ : P ⊆ ZZ q 𝓑 x y) (hPi : P ⊆ i) (hPj : P ⊆ j) :
    (#P : ℤ) + 1 ≤ 2 * (q ^ 2 + q + 1) - 1 := by
  obtain ⟨i1, i2, i3⟩ := mem_Q.1 o.hi
  obtain ⟨j1, j2, j3⟩ := mem_Q.1 hj
  have hne : i ≠ j := fun h => hyj (h ▸ i3)
  have hx : x ∉ P := fun h => by
    have h1 := mem_ZZ.1 (hPZ h)
    rw [cnt_Q_left] at h1
    have h2 := o.card_I
    have h3 := o.cfg.hqz
    have h4 : (q : ℤ) ^ 2 + q + 1 = q + 1 := by rw [← h2, h1]; push_cast; ring
    nlinarith
  have h1 := card_le_card (insert_subset (mem_inter.2 ⟨i2, j2⟩) (subset_inter hPi hPj))
  rw [card_insert_of_notMem hx] at h1
  refine le_trans ?_ (o.cfg.inter_le i1 j1 hne)
  exact_mod_cast h1

/-- Two different eligible lines cannot both have witnesses. -/
lemma not_two (o : Ovl q 𝓑 x y S w i) {L M : Finset (Finset X)} (hL : L ∈ elig q 𝓑 x y w i)
    (hM : M ∈ elig q 𝓑 x y w i) (hLM : L ≠ M) {z u : X} (hz : z ∈ on q 𝓑 x y L)
    (hu : u ∈ on q 𝓑 x y M) (hz0 : g q 𝓑 x w z = 0) (hu0 : g q 𝓑 x w u = 0) : False := by
  obtain ⟨j, j1, j2, j3, -, j5⟩ := o.witness hL hz hz0
  obtain ⟨j', k1, k2, k3, k4, k5⟩ := o.witness hM hu hu0
  obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
  have hui : u ∈ i := by
    have := (mem_filter.1 hM).2.1
    rw [← hu2] at this; exact (mem_sg.1 this).2
  have huj : u ∈ j := j5 u hu1 hui (by rw [hu2]; exact hLM.symm)
  have hjj : j = j' := k4 j j1 j2 huj
  have hall : ZZ q 𝓑 x y ∩ i ⊆ j := by
    intro a ha
    obtain ⟨a1, a2⟩ := mem_inter.1 ha
    by_cases h1 : sg 𝓑 x y a = L
    · rw [hjj]; exact k5 a a1 a2 (by rw [h1]; exact hLM)
    · exact j5 a a1 a2 h1
  have h1 := o.common_le j1 j2 inter_subset_left inter_subset_right hall
  have h2 := o.short_in
  have h3 := o.small
  have h4 := Cfg.om_le_XX o.sel o.mem
  have h5 := o.pos
  have hq := o.cfg.hqz
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 3 by linarith) (sq_nonneg (q : ℤ))]

/-- The short points on any set of signature lines. Each point has only one signature. -/
lemma sum_on (o : Ovl q 𝓑 x y S w i) (E : Finset (Finset (Finset X)))
    (c : ℤ)
    (hc : ∀ L ∈ E, c ≤ ∑ z ∈ on q 𝓑 x y L, g q 𝓑 x w z) :
    #E * c ≤ q + XX q 𝓑 x y S + (q - 2) * om q 𝓑 x y w := by
  have h1 : ∑ L ∈ E, ∑ z ∈ on q 𝓑 x y L, g q 𝓑 x w z
      = ∑ z ∈ E.biUnion (on q 𝓑 x y), g q 𝓑 x w z := by
    rw [sum_biUnion]
    intro L _ M _ hLM
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    exact hLM ((mem_filter.1 hz).2.symm.trans (mem_filter.1 hz').2)
  have hX : XX q 𝓑 x y S < q ^ 2 := by
    have := o.small
    have : (0 : ℤ) ≤ #(TT q 𝓑 x y S) := by positivity
    linarith
  have h2 := o.budget (P := E.biUnion (on q 𝓑 x y)) (by
    rw [disjoint_left]
    intro z hz hzS
    obtain ⟨L, -, hzL⟩ := mem_biUnion.1 hz
    exact disjoint_left.1 (o.cfg.split_points o.sel hX).2.1 (mem_union_left _ hzS)
      (mem_filter.1 hzL).1)
  rw [← h1] at h2
  refine le_trans ?_ h2
  rw [← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ hc

/-- A line without witnesses costs at least `q ^ 2 - t`. -/
lemma cost (o : Ovl q 𝓑 x y S w i) {L : Finset (Finset X)} (hL : L ∈ elig q 𝓑 x y w i)
    (hno : ∀ z ∈ on q 𝓑 x y L, g q 𝓑 x w z ≠ 0) :
    (q : ℤ) ^ 2 - #(TT q 𝓑 x y S) ≤ ∑ z ∈ on q 𝓑 x y L, g q 𝓑 x w z := by
  refine ((o.cfg.on_bounds o.sel o.small (mem_filter.1 hL).1).1).trans ?_
  rw [← mul_one (#(on q 𝓑 x y L) : ℤ), ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun z hz => ?_
  have h1 := o.cfg.g_nonneg o.x_ne z
  have h2 := hno z hz
  omega


/-- An eligible pencil has at most one line containing a witness. -/
lemma erase_witness (o : Ovl q 𝓑 x y S w i) :
    ∃ L₀, ∀ L ∈ (elig q 𝓑 x y w i).erase L₀,
      ∀ z ∈ on q 𝓑 x y L, g q 𝓑 x w z ≠ 0 := by
  by_cases hex : ∃ L ∈ elig q 𝓑 x y w i, ∃ z ∈ on q 𝓑 x y L, g q 𝓑 x w z = 0
  · obtain ⟨L₀, hL₀, z, hz, hz0⟩ := hex
    refine ⟨L₀, fun L hL u hu hu0 => ?_⟩
    exact o.not_two hL₀ (mem_of_mem_erase hL) (ne_of_mem_erase hL).symm hz hu hz0 hu0
  · push Not at hex
    exact ⟨∅, fun L hL => hex L (mem_of_mem_erase hL)⟩

/-- Pool all omitted blocks before using the budget. -/
lemma pooled (o : Ovl q 𝓑 x y S w i) (hd : om q 𝓑 x y w ≤ (q : ℤ)) : False := by
  let W := Q 𝓑 x y \ sg 𝓑 x y w
  have hwcard : (#W : ℤ) = om q 𝓑 x y w := by
    have he := card_sdiff_add_card_eq_card (sg_sub 𝓑 x y w)
    rw [card_sg] at he
    have he' := cnt_om q 𝓑 x y w
    have hi := o.card_I
    unfold W
    omega
  have ov : ∀ j ∈ W, Ovl q 𝓑 x y S w j := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
    exact ⟨o.cfg, o.sel, o.small, o.mem, o.pos, o.tight, h1,
      fun h => h2 (mem_sg.2 ⟨h1, h⟩)⟩
  have hex : ∀ j ∈ W, ∃ L₀, ∀ L ∈ (elig q 𝓑 x y w j).erase L₀,
      ∀ z ∈ on q 𝓑 x y L, g q 𝓑 x w z ≠ 0 :=
    fun j hj => (ov j hj).erase_witness
  choose! skipLine hskip using hex
  let E := fun j => (elig q 𝓑 x y w j).erase (skipLine j)
  have hdis : (W : Set (Finset X)).PairwiseDisjoint E := by
    intro j hj k hk hjk
    rw [Function.onFun, disjoint_left]
    intro L hjL hkL
    have h1 := (mem_filter.1 (mem_of_mem_erase hjL)).2.2
    have h2 := (mem_filter.1 (mem_of_mem_erase hkL)).2.1
    exact (ov k hk).hwi (h1 k h2 hjk.symm)
  have heach : ∀ j ∈ W, (q : ℤ) + 1 - om q 𝓑 x y w ≤ (#(E j) : ℤ) := by
    intro j hj
    have h1 := (ov j hj).card_elig
    have h2 := pred_card_le_card_erase (s := elig q 𝓑 x y w j) (a := skipLine j)
    unfold E
    omega
  have hmany : om q 𝓑 x y w * ((q : ℤ) + 1 - om q 𝓑 x y w) ≤ (#(W.biUnion E) : ℤ) := by
    have hsum : (#W : ℤ) * ((q : ℤ) + 1 - om q 𝓑 x y w) ≤
        ∑ j ∈ W, (#(E j) : ℤ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ heach
    rw [hwcard] at hsum
    rw [card_biUnion hdis]
    push_cast
    exact hsum
  have hcost := o.sum_on (W.biUnion E) ((q : ℤ)^2 - #(TT q 𝓑 x y S)) (by
    intro L hL
    obtain ⟨j, hj, hjL⟩ := mem_biUnion.1 hL
    exact (ov j hj).cost (mem_of_mem_erase hjL) (hskip j hj L hjL))
  have hq := o.cfg.hqz
  have hp := o.pos
  have hx := Cfg.om_le_XX o.sel o.mem
  have hs := o.small
  have hlines : (q : ℤ) ≤ (#(W.biUnion E) : ℤ) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ om q 𝓑 x y w - 1 by omega) (sub_nonneg.mpr hd)]
  have htail : XX q 𝓑 x y S + 2 ≤ (q : ℤ)^2 - #(TT q 𝓑 x y S) := by omega
  have hprod := mul_le_mul hlines htail (by omega) (by positivity)
  have hdiff := mul_nonneg (show (0 : ℤ) ≤ q - 2 by omega) (sub_nonneg.mpr hx)
  nlinarith

end Ovl

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)} {x y w : X} {S : Finset X}

omit [Fintype X] in
lemma om_comm (q : ℕ) (𝓑 : Finset (Finset X)) (x y z : X) : om q 𝓑 x y z = om q 𝓑 y x z := by
  unfold om; rw [g_comm]

lemma sel_symm (hS : Sel q 𝓑 x y S) : Sel q 𝓑 y x S where
  ne := hS.ne.symm
  tight := by rw [f_comm]; exact hS.tight
  left := hS.right
  right := hS.left
  card := hS.card
  top := fun z hz u hu => by rw [g_comm q 𝓑 y x, g_comm q 𝓑 y x]; exact hS.top z hz u hu

/-- The bound (5) for a source with `X > 0`. -/
lemma src_small (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) (hd : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y)
    (hw : w ∈ S) (hw0 : 0 < om q 𝓑 x y w)
    (hmin : ∀ z ∈ S, om q 𝓑 x y z = 0 ∨ om q 𝓑 x y w ≤ om q 𝓑 x y z) :
    #(TT q 𝓑 x y S) + XX q 𝓑 x y S < (q : ℤ) ^ 2 - 1 := by
  rcases h.hq.eq_or_lt with h3 | h4
  · have hq : (q : ℤ) = 3 := by exact_mod_cast h3.symm
    obtain ⟨-, -, h1, -⟩ := h.src_three hS h3.symm (by rw [hq] at hd; linarith) hw hw0 hmin
    rw [hq]; linarith
  · have hq : (4 : ℤ) ≤ q := by exact_mod_cast h4
    have h1 := h.XX_le_big hS h4 hd
    have h2 := h.card_TT_le hS
    nlinarith


/-- A minimum is needed only to read the bounds in Source.lean. -/
lemma bounds_any (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S)
    (hd : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y) (hw : w ∈ S) (hw0 : 0 < om q 𝓑 x y w) :
    (#(TT q 𝓑 x y S) + XX q 𝓑 x y S < (q : ℤ)^2 - 1) ∧ om q 𝓑 x y w ≤ (q : ℤ) := by
  have hne : ({z ∈ S | 0 < om q 𝓑 x y z} : Finset X).Nonempty :=
    ⟨w, mem_filter.2 ⟨hw, hw0⟩⟩
  obtain ⟨u, hu, hmin⟩ := exists_min_image _ (fun z => om q 𝓑 x y z) hne
  obtain ⟨huS, hu0⟩ := mem_filter.1 hu
  have hmu : ∀ z ∈ S, om q 𝓑 x y z = 0 ∨ om q 𝓑 x y u ≤ om q 𝓑 x y z := by
    intro z hz
    rcases (om_nonneg hS.tight z).eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (hmin z (mem_filter.2 ⟨hz, h1⟩))
  refine ⟨h.src_small hS hd huS hu0 hmu, ?_⟩
  rcases h.hq.eq_or_lt with h3 | h4
  · have hq : (q : ℤ) = 3 := by exact_mod_cast h3.symm
    obtain ⟨hX, -, -, hcases⟩ :=
      h.src_three hS h3.symm (by rw [hq] at hd; linarith) huS hu0 hmu
    by_cases heq : u = w
    · subst u
      omega
    · have hp : om q 𝓑 x y u ≤ ∑ z ∈ S.erase w, om q 𝓑 x y z :=
        single_le_sum (f := fun z => om q 𝓑 x y z) (fun z _ => om_nonneg hS.tight z)
          (mem_erase.2 ⟨heq, huS⟩)
      unfold XX at hX
      rw [← add_sum_erase _ _ hw] at hX
      omega
  · have hX := h.XX_le_big hS h4 hd
    have hx := om_le_XX hS hw
    omega

theorem overlap_any_left (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S)
    (hd : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y) (hw : w ∈ S) (hw0 : 0 < om q 𝓑 x y w) :
    f q 𝓑 x w ≠ 0 := by
  obtain ⟨hs, hdq⟩ := h.bounds_any hS hd hw hw0
  intro ht
  -- a block through `xy` without `w`
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ Q 𝓑 x y, w ∉ i := by
    by_contra! hcon
    have h1 := cnt_om q 𝓑 x y w
    rw [cnt_eq_card hcon] at h1
    have h2 := hS.tight
    unfold f at h2
    linarith

  have o : Ovl q 𝓑 x y S w i := ⟨h, hS, hs, hw, hw0, ht, hi, hwi⟩
  exact o.pooled hdq

/-- Every positively omitted selected point gives two positive pairs. -/
theorem overlap_any (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S)
    (hd : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y) (hw : w ∈ S) (hw0 : 0 < om q 𝓑 x y w) :
    f q 𝓑 x w ≠ 0 ∧ f q 𝓑 y w ≠ 0 :=
  ⟨h.overlap_any_left hS hd hw hw0,
    h.overlap_any_left (sel_symm hS) (by rwa [dd_comm]) hw (by rwa [om_comm])⟩

/-- The overlap lemma, for the pair `xw`. -/
theorem overlap_left (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S)
    (hd : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y) (hw : w ∈ S) (hw0 : 0 < om q 𝓑 x y w)
    (hmin : ∀ z ∈ S, om q 𝓑 x y z = 0 ∨ om q 𝓑 x y w ≤ om q 𝓑 x y z) :
    f q 𝓑 x w ≠ 0 :=
  h.overlap_any_left hS hd hw hw0

/-- The overlap lemma: both pairs are positive. -/
theorem overlap (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S)
    (hd : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y) (hw : w ∈ S) (hw0 : 0 < om q 𝓑 x y w)
    (hmin : ∀ z ∈ S, om q 𝓑 x y z = 0 ∨ om q 𝓑 x y w ≤ om q 𝓑 x y z) :
    f q 𝓑 x w ≠ 0 ∧ f q 𝓑 y w ≠ 0 :=
  h.overlap_any hS hd hw hw0

end Cfg

end LineDeletion
