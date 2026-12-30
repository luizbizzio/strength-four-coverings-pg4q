/-
Author: James Sealtiel (strengthened overlap). Lean code prepared with Dot.
That the overlap extends to point deletion was noticed by Claude Opus 5.6 (Anthropic).
Independent indexed incidence kernel, with no covering-number contradiction,
no spectral allocation theorem, and no choice of a minimum omission.
-/
import Mathlib

open Finset
open scoped BigOperators
namespace DotLean003.UnifiedOverlap
noncomputable section

variable {P J : Type*} [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]

def n (q : ℕ) : ℤ := (q:ℤ)^2+q+1
def l (q : ℕ) : ℤ := q+1
def k (q e : ℕ) : ℤ := (q:ℤ)*n q+e

def link (B : J → Finset P) (x y : P) : Finset J :=
  univ.filter (fun i => x∈B i ∧ y∈B i)
def sig (B : J → Finset P) (U : Finset J) (z : P) : Finset J :=
  U.filter (fun i => z∈B i)
def g (q : ℕ) (B : J → Finset P) (U : Finset J) (z : P) : ℤ :=
  ((sig B U z).card:ℤ)-l q
def om (q : ℕ) (B : J → Finset P) (U : Finset J) (z : P) : ℤ :=
  n q-((sig B U z).card:ℤ)
def shorts (q : ℕ) (B : J → Finset P) (U : Finset J) : Finset P :=
  univ.filter (fun z => g q B U z=0)
def tail (q : ℕ) (B : J → Finset P) (U : Finset J) (S : Finset P) : Finset P :=
  (univ\S).filter (fun z => 0<g q B U z)
def Xsum (q : ℕ) (B : J → Finset P) (U : Finset J) (S : Finset P) : ℤ :=
  ∑ z∈S,om q B U z
def fiber (q : ℕ) (B : J → Finset P) (U L : Finset J) : Finset P :=
  (shorts q B U).filter (fun z => sig B U z=L)

structure Base (q e : ℕ) (B : J → Finset P) : Prop where
  hq : 3≤q
  he : e≤1
  point_card : (Fintype.card P:ℤ)=(q:ℤ)*k q e
  size : ∀ i, ((B i).card:ℤ)=k q e
  pair_min : ∀ x y, x≠y → n q≤((link B x y).card:ℤ)
  triple_min : ∀ x y z, x≠y → x≠z → y≠z →
    l q≤((sig B (link B x y) z).card:ℤ)
  cover4 : ∀ x y z w, x≠y → x≠z → x≠w → y≠z → y≠w → z≠w →
    ∃ i, x∈B i ∧ y∈B i ∧ z∈B i ∧ w∈B i
  inter_le : ∀ i j, i≠j → ((B i∩B j).card:ℤ)≤2*n q

/-- Recovered plane hypotheses; point and line adapters derive them
from the actual short signatures. No line multiplicity lower bound is assumed. -/
structure Source (q : ℕ) (B : J → Finset P) (x y : P) (S : Finset P)
    (LL : Finset (Finset J)) : Prop where
  ne : x≠y
  tight : ((link B x y).card:ℤ)=n q
  left : x∈S
  right : y∈S
  selected_card : (S.card:ℤ)=l q
  small : ((tail q B (link B x y) S).card:ℤ)+Xsum q B (link B x y) S≤(q:ℤ)^2-2
  om_cap : ∀ z∈S, om q B (link B x y) z≤q
  lines_eq : LL=(shorts q B (link B x y)).image (sig B (link B x y))
  meet : ∀ L∈LL, ∀ M∈LL, L≠M → (L∩M).card=1
  degree : ∀ i∈link B x y, ((LL.filter fun L=>i∈L).card:ℤ)=l q

lemma mem_link {B : J→Finset P} {x y : P} {i : J} :
    i∈link B x y ↔ x∈B i ∧ y∈B i := by simp [link]
lemma mem_sig {B : J→Finset P} {U : Finset J} {z : P} {i : J} :
    i∈sig B U z ↔ i∈U ∧ z∈B i := by simp [sig]
lemma sig_sub (B : J→Finset P) (U : Finset J) (z : P) : sig B U z⊆U :=
  filter_subset _ _
lemma link_comm (B : J→Finset P) (x y : P) : link B x y=link B y x := by
  ext i; simp [mem_link,and_comm]
lemma mem_shorts {q : ℕ} {B : J→Finset P} {U : Finset J} {z : P} :
    z∈shorts q B U ↔ g q B U z=0 := by simp [shorts]
lemma mem_tail {q : ℕ} {B : J→Finset P} {U : Finset J} {S : Finset P} {z : P} :
    z∈tail q B U S ↔ z∉S ∧ 0<g q B U z := by simp [tail]
lemma mem_fiber {q : ℕ} {B : J→Finset P} {U L : Finset J} {z : P} :
    z∈fiber q B U L ↔ z∈shorts q B U ∧ sig B U z=L := by simp [fiber]

lemma sig_left (B : J→Finset P) (x y : P) : sig B (link B x y) x=link B x y := by
  ext i; simp only [mem_sig,mem_link]; tauto
lemma sig_right (B : J→Finset P) (x y : P) : sig B (link B x y) y=link B x y := by
  ext i; simp only [mem_sig,mem_link]; tauto
lemma om_nonneg {q : ℕ} {B : J→Finset P} {x y z : P}
    (ht : ((link B x y).card:ℤ)=n q) : 0≤om q B (link B x y) z := by
  have hh : ((sig B (link B x y) z).card:ℤ)≤((link B x y).card:ℤ) :=
    by exact_mod_cast card_le_card (sig_sub B (link B x y) z)
  unfold om; omega

lemma g_left {q : ℕ} {B : J→Finset P} {x y : P}
    (ht : ((link B x y).card:ℤ)=n q) : g q B (link B x y) x=(q:ℤ)^2 := by
  unfold g; rw [sig_left,ht]; unfold n l; ring
lemma g_right {q : ℕ} {B : J→Finset P} {x y : P}
    (ht : ((link B x y).card:ℤ)=n q) : g q B (link B x y) y=(q:ℤ)^2 := by
  unfold g; rw [sig_right,ht]; unfold n l; ring
lemma g_nonneg {q e : ℕ} {B : J→Finset P} (h : Base q e B) {x y : P}
    (hne : x≠y) (ht : ((link B x y).card:ℤ)=n q) (z : P) :
    0≤g q B (link B x y) z := by
  by_cases hz : z=x
  · subst z; rw [g_left ht]; positivity
  by_cases hz' : z=y
  · subst z; rw [g_right ht]; positivity
  unfold g
  have := h.triple_min x y z hne (Ne.symm hz) (Ne.symm hz')
  omega

lemma sum_sig {q e : ℕ} {B : J→Finset P} (h : Base q e B)
    (U : Finset J) (A : Finset P) :
    ∑ z∈A,((sig B U z).card:ℤ) = ∑ i∈U,((A∩B i).card:ℤ) := by
  have e1 : ∀ z, ((sig B U z).card:ℤ)=∑ _i∈sig B U z,(1:ℤ) := by intro z; simp
  have e2 : ∀ i, ((A∩B i).card:ℤ)=∑ _z∈A∩B i,(1:ℤ) := by intro i; simp
  simp_rw [e1,e2]
  refine sum_comm' fun z i=>?_
  simp only [mem_sig,mem_inter]; tauto

lemma sum_g {q e : ℕ} {B : J→Finset P} (h : Base q e B) {x y : P}
    (ht : ((link B x y).card:ℤ)=n q) :
    ∑ z,g q B (link B x y) z=k q e := by
  unfold g
  rw [sum_sub_distrib,sum_sig h]
  simp only [univ_inter,h.size,sum_const,nsmul_eq_mul,card_univ,h.point_card,ht]
  unfold n l k; ring

namespace Source
variable {q e : ℕ} {B : J→Finset P} {x y : P} {S : Finset P} {LL : Finset (Finset J)}

lemma X_nonneg (s : Source q B x y S LL) :
    0≤Xsum q B (link B x y) S := by
  unfold Xsum
  exact sum_nonneg fun z _=>om_nonneg s.tight
lemma om_le_X (s : Source q B x y S LL) {z : P} (hz : z∈S) :
    om q B (link B x y) z≤Xsum q B (link B x y) S := by
  unfold Xsum
  exact single_le_sum (f:=om q B (link B x y)) (fun z _=>om_nonneg s.tight) hz
lemma selected_long (s : Source q B x y S LL) {z : P} (hz : z∈S) :
    0<g q B (link B x y) z := by
  have hc : (0:ℤ)≤((tail q B (link B x y) S).card:ℤ) := by positivity
  have h1 := s.small
  have h2 := s.om_le_X hz
  unfold om n at h2
  unfold g l
  omega
lemma line_subset (s : Source q B x y S LL) {L : Finset J} (hL : L∈LL) :
    L⊆link B x y := by
  rw [s.lines_eq] at hL
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hL
  exact sig_sub _ _ _
lemma line_size (s : Source q B x y S LL) {L : Finset J} (hL : L∈LL) :
    (L.card:ℤ)=l q := by
  rw [s.lines_eq] at hL
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hL
  have H:=mem_shorts.mp hz
  unfold g at H
  omega

lemma split_points (h : Base q e B) (s : Source q B x y S LL) :
    (S∪tail q B (link B x y) S)ᶜ=shorts q B (link B x y) := by
  ext z
  simp only [mem_compl,mem_union,mem_tail,mem_shorts]
  have hn:=g_nonneg h s.ne s.tight z
  by_cases hz:z∈S
  · have hp:=s.selected_long hz
    simp [hz,ne_of_gt hp]
  · simp [hz]
    omega

lemma short_not_selected (s : Source q B x y S LL) {z : P}
    (hz : z∈shorts q B (link B x y)) : z∉S := by
  intro hS
  have hp:=s.selected_long hS
  have hh:=mem_shorts.mp hz
  omega

lemma sig_intersect_line (h : Base q e B) (s : Source q B x y S LL)
    (z : P) {L : Finset J} (hL : L∈LL) :
    (sig B (link B x y) z∩L).Nonempty := by
  have hK := s.line_subset hL
  have hLpos : L.Nonempty := by
    have hl:=s.line_size hL
    unfold l at hl
    apply card_pos.mp
    omega
  by_cases hx:z=x
  · subst z; rw [sig_left,inter_eq_right.mpr hK];exact hLpos
  by_cases hy:z=y
  · subst z; rw [sig_right,inter_eq_right.mpr hK];exact hLpos
  rw [s.lines_eq] at hL
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hL
  by_cases hz:z=u
  · subst z; simpa using hLpos
  have hun:=s.short_not_selected hu
  have hxu:x≠u:=fun he=>hun (he▸s.left)
  have hyu:y≠u:=fun he=>hun (he▸s.right)
  obtain ⟨i,hi1,hi2,hi3,hi4⟩:=h.cover4 x y z u s.ne (Ne.symm hx) hxu (Ne.symm hy) hyu hz
  exact ⟨i,mem_inter.mpr ⟨mem_sig.mpr ⟨mem_link.mpr ⟨hi1,hi2⟩,hi3⟩,
    mem_sig.mpr ⟨mem_link.mpr ⟨hi1,hi2⟩,hi4⟩⟩⟩

/-- Strong line multiplicity, not a premise. -/
lemma multiplicity (h : Base q e B) (s : Source q B x y S LL)
    {L : Finset J} (hL : L∈LL) :
    (q:ℤ)^2+e-((tail q B (link B x y) S).card:ℤ)≤
      ((fiber q B (link B x y) L).card:ℤ) := by
  let U:=link B x y
  let T:=tail q B U S
  let Z:=shorts q B U
  let m:=fiber q B U L
  have hsum0:=sum_sig h L (univ:Finset P)
  simp only [univ_inter,h.size,sum_const,nsmul_eq_mul,s.line_size hL] at hsum0
  have hEq : ∀ z, sig B L z=sig B U z∩L := by
    intro z; ext i
    simp only [mem_sig,mem_inter]
    have hs:=s.line_subset hL
    constructor
    · rintro ⟨hi,hz⟩;exact ⟨⟨hs hi,hz⟩,hi⟩
    · rintro ⟨⟨hi,hz⟩,hiL⟩;exact ⟨hiL,hz⟩
  simp_rw [hEq] at hsum0
  let c : P→ℤ:= fun z=>((sig B U z∩L).card:ℤ)-1
  have htotal : ∑ z,c z=k q e := by
    unfold c
    rw [sum_sub_distrib,hsum0,sum_const,nsmul_eq_mul,card_univ,h.point_card]
    unfold l; ring
  have hshort : ∑ z∈Z,c z=(q:ℤ)*m.card := by
    have hterm : ∀ z∈Z,c z=if sig B U z=L then (q:ℤ) else 0 := by
      intro z hz
      have hsig : sig B U z∈LL := by rw [s.lines_eq]; exact mem_image_of_mem _ hz
      by_cases heq:sig B U z=L
      · simp only [heq,if_true,c,inter_self,s.line_size hL,l];ring
      · rw [if_neg heq]
        unfold c
        rw [s.meet _ hsig _ hL heq]
        norm_num
    calc
      ∑ z∈Z,c z = ∑ z∈Z.filter (fun z=>sig B U z=L),(q:ℤ) := by
        rw [sum_filter]
        exact sum_congr rfl hterm
      _ = (q:ℤ)*m.card := by
        change (∑ _z∈m,(q:ℤ))=_
        rw [sum_const,nsmul_eq_mul,mul_comm]
  have hsplit : Z=(S∪T)ᶜ := (s.split_points h).symm
  have hbound : ∑ z∈S∪T,c z≤(q:ℤ)*(l q+T.card) := by
    have H : ∑ z∈S∪T,c z≤∑ _z∈S∪T,(q:ℤ) := by
      refine sum_le_sum fun z hz=>?_
      have hC : ((sig B U z∩L).card:ℤ)≤L.card := by exact_mod_cast card_le_card inter_subset_right
      have hL' := s.line_size hL
      unfold c l at *
      omega
    have hcard : ((S∪T).card:ℤ)≤l q+T.card := by
      have H:=card_union_le S T
      have H' : ((S∪T).card:ℤ)≤(S.card:ℤ)+T.card:=by exact_mod_cast H
      rw [s.selected_card] at H';exact H'
    rw [sum_const,nsmul_eq_mul] at H
    exact H.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_left hcard (by positivity))
  have hsum:=sum_add_sum_compl (S∪T) c
  rw [←hsplit,hshort,htotal] at hsum
  have hq : (3:ℤ)≤q:=by exact_mod_cast h.hq
  have hE : (e:ℤ)≤1:=by exact_mod_cast h.he
  have H : (q:ℤ)*((q:ℤ)^2-T.card)+e≤(q:ℤ)*m.card := by
    unfold k n at hsum
    unfold l at hbound
    nlinarith
  change (q:ℤ)^2+e-(T.card:ℤ)≤(m.card:ℤ)
  by_contra hn
  have H' : (m.card:ℤ)≤(q:ℤ)^2+e-T.card-1:=Int.le_sub_one_iff.mpr (lt_of_not_ge hn)
  have H'':=mul_le_mul_of_nonneg_left H' (show (0:ℤ)≤q by positivity)
  have hE0 : (0:ℤ)≤e:=by positivity
  nlinarith [mul_nonneg (show (0:ℤ)≤(q:ℤ)-1 by omega) (show (0:ℤ)≤1-(e:ℤ) by omega)]

end Source

def elig (B : J→Finset P) (LL : Finset (Finset J)) (w : P) (i : J) :
    Finset (Finset J) := LL.filter (fun L=>i∈L ∧ ∀ j∈L,j≠i→w∈B j)

/-- Temporarily suppose the replacement pair xw is tight. -/
structure Ovl (q e : ℕ) (B : J→Finset P) (x y : P) (S : Finset P)
    (LL : Finset (Finset J)) (w : P) : Prop where
  base : Base q e B
  source : Source q B x y S LL
  mem : w∈S
  pos : 0<om q B (link B x y) w
  tightR : ((link B x w).card:ℤ)=n q

lemma filter_partition {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α→Prop) [DecidablePred p] :
    (s.filter p).card+(s.filter fun a=>¬p a).card=s.card := by
  have hh : s.filter (fun a=>¬p a)=s\s.filter p := by
    ext a; simp only [mem_filter,mem_sdiff];tauto
  rw [hh,add_comm]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

namespace Ovl
variable {q e : ℕ} {B : J→Finset P} {x y w : P} {S : Finset P} {LL : Finset (Finset J)}
local notation "I₀" => link B x y
local notation "R₀" => link B x w
local notation "W₀" => I₀ \ sig B I₀ w
local notation "V₀" => R₀ \ I₀
local notation "a₀" => om q B I₀ w
local notation "X₀" => Xsum q B I₀ S
local notation "T₀" => tail q B I₀ S
local notation "Z₀" => shorts q B I₀
local notation "H₀" => (q:ℤ)+e+X₀+((q:ℤ)-2)*a₀

lemma x_ne (o : Ovl q e B x y S LL w) : x≠w := by
  intro h;subst w
  have hp:=o.pos
  unfold om at hp
  rw [sig_left,o.source.tight] at hp
  omega
lemma y_ne (o : Ovl q e B x y S LL w) : y≠w := by
  intro h;subst w
  have hp:=o.pos
  unfold om at hp
  rw [sig_right,o.source.tight] at hp
  omega

lemma W_card (o : Ovl q e B x y S LL w) : ((W₀).card:ℤ)=a₀ := by
  have H:=card_sdiff_add_card_eq_card (sig_sub B I₀ w)
  have hc : ((W₀).card:ℤ)+(sig B I₀ w).card=(I₀).card:=by exact_mod_cast H
  rw [o.source.tight] at hc
  unfold om; omega

lemma gR_ge (o : Ovl q e B x y S LL w) (z : P) :
    (q:ℤ)^2-om q B I₀ z-a₀≤g q B R₀ z := by
  have H := card_union_add_card_inter (sig B I₀ z) (sig B I₀ w)
  have hc : (((sig B I₀ z∪sig B I₀ w).card):ℤ)+(sig B I₀ z∩sig B I₀ w).card =
      (sig B I₀ z).card+(sig B I₀ w).card := by exact_mod_cast H
  have h1 : (((sig B I₀ z∪sig B I₀ w).card):ℤ)≤(I₀).card :=
    by exact_mod_cast card_le_card (union_subset (sig_sub B I₀ z) (sig_sub B I₀ w))
  have hsub : sig B I₀ z∩sig B I₀ w⊆sig B R₀ z := by
    intro j hj
    simp only [mem_inter,mem_sig,mem_link] at hj ⊢
    tauto
  have h2 : (((sig B I₀ z∩sig B I₀ w).card):ℤ)≤(sig B R₀ z).card :=
    by exact_mod_cast card_le_card hsub
  rw [o.source.tight] at h1
  unfold om g n l at *
  linarith

/-- The budget of the second tight link, counting selected endpoint corrections once. -/
lemma budget (o : Ovl q e B x y S LL w) {A : Finset P} (hA : Disjoint A S) :
    ∑ z∈A,g q B R₀ z≤H₀ := by
  have hg:=sum_g o.base o.tightR
  rw [←sum_add_sum_compl S] at hg
  have h2 : ∑ z∈A,g q B R₀ z≤∑ z∈Sᶜ,g q B R₀ z :=
    sum_le_sum_of_subset_of_nonneg (fun z hz=>mem_compl.mpr (disjoint_left.mp hA hz))
      (fun z _ _=>g_nonneg o.base o.x_ne o.tightR z)
  have h3 : ∑ z∈S, (((q:ℤ)^2-om q B I₀ z-a₀)+
      ((if z=x then a₀ else 0)+(if z=w then 2*a₀ else 0)))≤
      ∑ z∈S,g q B R₀ z := by
    refine sum_le_sum fun z _=>?_
    by_cases hx:z=x
    · subst z
      rw [if_pos rfl,if_neg o.x_ne,g_left o.tightR]
      have H : om q B I₀ x=0:=by unfold om;rw [sig_left,o.source.tight];ring
      rw [H];ring_nf;exact le_rfl
    by_cases hw:z=w
    · subst z
      rw [if_neg hx,if_pos rfl,g_right o.tightR]
      ring_nf;exact le_rfl
    rw [if_neg hx,if_neg hw,add_zero,add_zero]
    exact o.gR_ge z
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    sum_ite_eq',sum_ite_eq',if_pos o.source.left,if_pos o.mem,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,o.source.selected_card] at h3
  change _-X₀-_+_≤_ at h3
  unfold k n l at *
  linarith

/-- Every other omitted label excludes at most one line through i. -/
lemma eligible_count (o : Ovl q e B x y S LL w) {i : J} (hi : i∈W₀) :
    (q:ℤ)+2-a₀≤((elig B LL w i).card:ℤ) := by
  have hiI := (mem_sdiff.mp hi).1
  have hwi : w∉B i:=fun hw=>(mem_sdiff.mp hi).2 (mem_sig.mpr ⟨hiI,hw⟩)
  have hdeg:=o.source.degree i hiI
  have hd:=filter_partition (LL.filter fun L=>i∈L)
      (fun L=>∀ j∈L,j≠i→w∈B j)
  rw [filter_filter,filter_filter] at hd
  have hbad : ((LL.filter (fun L=>i∈L ∧ ¬∀ j∈L,j≠i→w∈B j)).card)≤((W₀).erase i).card := by
    have hex : ∀ L∈LL.filter (fun L=>i∈L ∧ ¬∀ j∈L,j≠i→w∈B j), ∃ j∈L,j≠i ∧ w∉B j := by
      intro L hL
      have H:=(mem_filter.mp hL).2.2
      push_neg at H
      exact H
    letI : Nonempty J := ⟨i⟩
    choose! ch hch using hex
    refine card_le_card_of_injOn ch (fun L hL=>?_) ?_
    · obtain ⟨hj,hji,hnw⟩:=hch L hL
      have hI:=o.source.line_subset (mem_filter.mp hL).1 hj
      exact mem_erase.mpr ⟨hji,mem_sdiff.mpr ⟨hI,fun H=>hnw (mem_sig.mp H).2⟩⟩
    · intro L hL M hM hLM
      by_contra hne
      obtain ⟨hj,hji,_⟩:=hch L hL
      obtain ⟨hk,_,_⟩:=hch M hM
      have hmeet:=o.source.meet L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 hne
      exact hji (card_le_one.mp hmeet.le _ (mem_inter.mpr ⟨hj,hLM ▸ hk⟩) _
        (mem_inter.mpr ⟨(mem_filter.mp hL).2.1,(mem_filter.mp hM).2.1⟩))
  have hcard:=card_erase_add_one hi
  have hw:=o.W_card
  have hbad' : ((LL.filter (fun L=>i∈L ∧ ¬∀ j∈L,j≠i→w∈B j)).card:ℤ)≤((W₀).erase i).card :=
    by exact_mod_cast hbad
  have hcard' : (((W₀).erase i).card:ℤ)+1=(W₀).card:=by exact_mod_cast hcard
  have hd' : ((elig B LL w i).card:ℤ)+(LL.filter (fun L=>i∈L ∧ ¬∀ j∈L,j≠i→w∈B j)).card =
      (LL.filter fun L=>i∈L).card:=by unfold elig;exact_mod_cast hd
  unfold l at hdeg
  omega

/-- An eligible line contributes exactly q original-link labels to R. -/
lemma gR_eq (o : Ovl q e B x y S LL w) {i : J} (hi : i∈W₀)
    {L : Finset J} (hL : L∈elig B LL w i) {z : P}
    (hz : z∈fiber q B I₀ L) :
    g q B R₀ z=((sig B V₀ z).card:ℤ)-1 := by
  obtain ⟨hLL,hiL,he⟩:=mem_filter.mp hL
  obtain ⟨hzS,hzL⟩:=mem_fiber.mp hz
  have hiI:=(mem_sdiff.mp hi).1
  have hnwi:w∉B i:=fun hw=>(mem_sdiff.mp hi).2 (mem_sig.mpr ⟨hiI,hw⟩)
  have hEq : (sig B R₀ z).filter (fun j=>j∈I₀)=L.erase i := by
    ext j
    rw [mem_filter,mem_erase,←hzL,mem_sig,mem_sig]
    constructor
    · rintro ⟨⟨hj,hzj⟩,hI⟩
      exact ⟨fun H=>hnwi (H ▸ (mem_link.mp hj).2),hI,hzj⟩
    · rintro ⟨hji,hI,hzj⟩
      have hmem : j∈L:=hzL ▸ mem_sig.mpr ⟨hI,hzj⟩
      exact ⟨⟨mem_link.mpr ⟨(mem_link.mp hI).1,he j hmem hji⟩,hzj⟩,hI⟩
  have hEq2 : (sig B R₀ z).filter (fun j=>¬j∈I₀)=sig B V₀ z := by
    ext j
    simp only [mem_filter,mem_sig,mem_sdiff];tauto
  have H:=filter_partition (sig B R₀ z) (fun j=>j∈I₀)
  rw [hEq,hEq2] at H
  have H' : ((L.erase i).card:ℤ)+(sig B V₀ z).card=(sig B R₀ z).card:=by exact_mod_cast H
  have hc:=card_erase_add_one hiL
  have hc' : ((L.erase i).card:ℤ)+1=L.card:=by exact_mod_cast hc
  rw [o.source.line_size hLL] at hc'
  unfold g
  omega

/-- A witness has a unique label in V, containing every short point of a different line through i. -/
lemma witness (o : Ovl q e B x y S LL w) {i : J} (hi : i∈W₀)
    {L : Finset J} (hL : L∈elig B LL w i) {z : P}
    (hz : z∈fiber q B I₀ L) (hz0 : g q B R₀ z=0) :
    ∃ j∈V₀, z∈B j ∧ (∀ j'∈V₀,z∈B j'→j'=j) ∧
      ∀ u∈Z₀,u∈B i→sig B I₀ u≠L→u∈B j := by
  have H:=o.gR_eq hi hL hz
  rw [hz0] at H
  have hc:(sig B V₀ z).card=1:=by omega
  obtain ⟨j,hj⟩:=card_eq_one.mp hc
  have hjm:j∈sig B V₀ z:=by rw [hj];simp
  obtain ⟨hjV,hjz⟩:=mem_sig.mp hjm
  have huniq : ∀ j'∈V₀,z∈B j'→j'=j := by
    intro j' hj' hz'
    have hm:=mem_sig.mpr ⟨hj',hz'⟩
    rw [hj] at hm
    exact mem_singleton.mp hm
  refine ⟨j,hjV,hjz,huniq,?_⟩
  intro u hu hui huL
  have hzS:=o.source.short_not_selected (mem_fiber.mp hz).1
  have huS:=o.source.short_not_selected hu
  have hzu:z≠u:=by intro e;subst u;exact huL (mem_fiber.mp hz).2
  have hxz:x≠z:=fun e=>hzS (e ▸ o.source.left)
  have hxu:x≠u:=fun e=>huS (e ▸ o.source.left)
  have hwz:w≠z:=fun e=>hzS (e ▸ o.mem)
  have hwu:w≠u:=fun e=>huS (e ▸ o.mem)
  obtain ⟨j',h'x,h'w,h'z,h'u⟩:=o.base.cover4 x w z u o.x_ne hxz hxu hwz hwu hzu
  have hj'R:=mem_link.mpr ⟨h'x,h'w⟩
  by_cases hj'I:j'∈I₀
  · obtain ⟨hLL,hiL,-⟩:=mem_filter.mp hL
    have huLL: sig B I₀ u∈LL:=by rw [o.source.lines_eq];exact mem_image_of_mem _ hu
    have hmeet:=o.source.meet _ hLL _ huLL (Ne.symm huL)
    have hI:= (mem_sdiff.mp hi).1
    have ht:=card_le_one.mp hmeet.le j'
      (mem_inter.mpr ⟨(mem_fiber.mp hz).2 ▸ mem_sig.mpr ⟨hj'I,h'z⟩,mem_sig.mpr ⟨hj'I,h'u⟩⟩) i
      (mem_inter.mpr ⟨hiL,mem_sig.mpr ⟨hI,hui⟩⟩)
    exact False.elim ((mem_sdiff.mp hi).2 (mem_sig.mpr ⟨hI,ht ▸ h'w⟩))
  · have hV':j'∈V₀:=mem_sdiff.mpr ⟨hj'R,hj'I⟩
    exact huniq j' hV' h'z ▸ h'u

lemma short_in (o : Ovl q e B x y S LL w) (i : J) :
    k q e-l q-(T₀).card≤((Z₀∩B i).card:ℤ) := by
  have hsplit:=o.source.split_points o.base
  have hs : B i\(S∪T₀)=Z₀∩B i := by
    ext z
    rw [←hsplit]
    simp only [mem_sdiff,mem_inter,mem_compl]
    tauto
  have hc : B i\((S∪T₀)∩B i)=Z₀∩B i := by
    rw [←hs];ext z;simp only [mem_sdiff,mem_inter];tauto
  have hsum:=card_sdiff_add_card_eq_card (inter_subset_right : (S∪T₀)∩B i⊆B i)
  rw [hc] at hsum
  have hh : ((Z₀∩B i).card:ℤ)+((S∪T₀)∩B i).card=(B i).card:=by exact_mod_cast hsum
  rw [o.base.size] at hh
  have hsub : (((S∪T₀)∩B i).card:ℤ)≤(S∪T₀).card:=by exact_mod_cast card_le_card inter_subset_left
  have hU : ((S∪T₀).card:ℤ)≤(S.card:ℤ)+(T₀).card:=by exact_mod_cast card_union_le S T₀
  rw [o.source.selected_card] at hU
  omega

lemma not_two (o : Ovl q e B x y S LL w) {i : J} (hi : i∈W₀)
    {L M : Finset J} (hL : L∈elig B LL w i) (hM : M∈elig B LL w i) (hne : L≠M)
    {z u : P} (hz : z∈fiber q B I₀ L) (hu : u∈fiber q B I₀ M)
    (hz0 : g q B R₀ z=0) (hu0 : g q B R₀ u=0) : False := by
  obtain ⟨j,hjV,hjz,_,jh⟩:=o.witness hi hL hz hz0
  obtain ⟨j',hj'V,hj'u,juq,j'u⟩:=o.witness hi hM hu hu0
  have hui:u∈B i:=by
    have H:=(mem_filter.mp hM).2.1
    rw [←(mem_fiber.mp hu).2] at H
    exact (mem_sig.mp H).2
  have huj:u∈B j:=jh u (mem_fiber.mp hu).1 hui (by rw [(mem_fiber.mp hu).2];exact Ne.symm hne)
  have heq:j=j':=juq j hjV huj
  have hall:Z₀∩B i⊆B j:=by
    intro t ht
    obtain ⟨htZ,hti⟩:=mem_inter.mp ht
    by_cases h:sig B I₀ t=L
    · rw [heq];exact j'u t htZ hti (by rw [h];exact hne)
    · exact jh t htZ hti h
  have hiI:=(mem_sdiff.mp hi).1
  have hjR:=(mem_sdiff.mp hjV).1
  have hjnot: j∉I₀:=(mem_sdiff.mp hjV).2
  have hij:i≠j:=fun H=>hjnot (H ▸ hiI)
  have hx: x∉Z₀∩B i:=fun H=>o.source.short_not_selected (mem_inter.mp H).1 o.source.left
  have hinc:insert x (Z₀∩B i)⊆B i∩B j :=
    insert_subset (mem_inter.mpr ⟨(mem_link.mp hiI).1,(mem_link.mp hjR).1⟩)
      (subset_inter inter_subset_right hall)
  have hcard:=card_le_card hinc
  rw [card_insert_of_not_mem hx] at hcard
  have hcard' : ((Z₀∩B i).card:ℤ)+1≤((B i∩B j).card:ℤ):=by exact_mod_cast hcard
  have hbound:=o.base.inter_le i j hij
  have hs:=o.short_in i
  have hX:=o.source.om_le_X o.mem
  have hp:=o.pos
  have hsmall:=o.source.small
  have hq : (3:ℤ)≤q:=by exact_mod_cast o.base.hq
  have he0 : (0:ℤ)≤e:=by positivity
  unfold k l n at *
  nlinarith [mul_nonneg (show (0:ℤ)≤(q:ℤ)-3 by omega) (sq_nonneg (q:ℤ)),
    mul_nonneg (show (0:ℤ)≤(q:ℤ)-3 by omega) (show (0:ℤ)≤q by positivity)]

lemma erase_witness (o : Ovl q e B x y S LL w) {i : J} (hi : i∈W₀) :
    ∃ L₀, ∀ L∈(elig B LL w i).erase L₀,∀ z∈fiber q B I₀ L,g q B R₀ z≠0 := by
  by_cases H:∃ L∈elig B LL w i,∃ z∈fiber q B I₀ L,g q B R₀ z=0
  · obtain ⟨L,hL,z,hz,hz0⟩:=H
    refine ⟨L,fun M hM u hu hu0=>?_⟩
    exact o.not_two hi hL (mem_of_mem_erase hM) (ne_of_mem_erase hM).symm hz hu hz0 hu0
  · push_neg at H
    exact ⟨∅,fun L hL z hz=>H L (mem_of_mem_erase hL) z hz⟩

lemma sum_on (o : Ovl q e B x y S LL w) (E : Finset (Finset J))
    (c : ℤ) (hc : ∀ L∈E,c≤∑ z∈fiber q B I₀ L,g q B R₀ z) :
    E.card*c≤H₀ := by
  have hdis : (E:Set (Finset J)).PairwiseDisjoint (fiber q B I₀) := by
    intro L hL M hM hLM
    rw [Function.onFun,disjoint_left]
    intro z hz hz'
    exact hLM ((mem_fiber.mp hz).2.symm.trans (mem_fiber.mp hz').2)
  have hsum : ∑ z∈E.biUnion (fiber q B I₀),g q B R₀ z =
      ∑ L∈E,∑ z∈fiber q B I₀ L,g q B R₀ z := by rw [sum_biUnion hdis]
  have H:=o.budget (A:=E.biUnion (fiber q B I₀)) (by
    rw [disjoint_left]
    intro z hz hS
    obtain ⟨L,_,hL⟩:=mem_biUnion.mp hz
    exact o.source.short_not_selected (mem_fiber.mp hL).1 hS)
  rw [hsum] at H
  apply le_trans _ H
  rw [←nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ hc

/-- Pooled contradiction; no minimum choice or replacement positivity assumed. -/
theorem pooled (o : Ovl q e B x y S LL w) : False := by
  have hwcard:=o.W_card
  have hex : ∀ j∈W₀,∃ L₀,∀ L∈(elig B LL w j).erase L₀,∀ z∈fiber q B I₀ L,g q B R₀ z≠0 :=
    fun j hj=>o.erase_witness hj
  choose! skip hskip using hex
  let E:=fun j=>(elig B LL w j).erase (skip j)
  have hdis : ((W₀ : Finset J):Set J).PairwiseDisjoint E := by
    intro j hj t ht hne
    rw [Function.onFun,disjoint_left]
    intro L hjL htL
    have h1:=(mem_filter.mp (mem_of_mem_erase hjL)).2.2
    have h2:=(mem_filter.mp (mem_of_mem_erase htL)).2.1
    have ht' : t∈(W₀) := ht
    exact (mem_sdiff.mp ht').2 (mem_sig.mpr ⟨(mem_sdiff.mp ht').1,h1 t h2 (Ne.symm hne)⟩)
  have heach : ∀ j∈W₀,(q:ℤ)+1-a₀≤((E j).card:ℤ) := by
    intro j hj
    have h1:=o.eligible_count hj
    have h2:=pred_card_le_card_erase (s:=elig B LL w j) (a:=skip j)
    have h2' : ((elig B LL w j).card:ℤ)-1≤((E j).card:ℤ):=by
      dsimp [E]
      omega
    omega
  have hmany : a₀*((q:ℤ)+1-a₀)≤(((W₀).biUnion E).card:ℤ) := by
    have hsum : ((W₀).card:ℤ)*((q:ℤ)+1-a₀)≤∑ j∈W₀,((E j).card:ℤ) := by
      rw [←nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ heach
    rw [hwcard] at hsum
    rw [card_biUnion hdis,Nat.cast_sum]
    exact hsum
  have hc : ∀ L∈(W₀).biUnion E,(q:ℤ)^2-(T₀).card≤∑ z∈fiber q B I₀ L,g q B R₀ z := by
    intro L hL
    obtain ⟨j,hj,hjL⟩:=mem_biUnion.mp hL
    have hLL: L∈LL:=(mem_filter.mp (mem_of_mem_erase hjL)).1
    have hm:=o.source.multiplicity o.base hLL
    have he0 : (0:ℤ)≤e:=by positivity
    refine le_trans (show (q:ℤ)^2-(T₀).card≤((fiber q B I₀ L).card:ℤ) by omega) ?_
    rw [←mul_one ((fiber q B I₀ L).card:ℤ),←nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun z hz=>?_
    have h1:=g_nonneg o.base o.x_ne o.tightR z
    have h2:=hskip j hj L hjL z hz
    omega
  have hcost:=o.sum_on ((W₀).biUnion E) ((q:ℤ)^2-(T₀).card) hc
  have hq : (3:ℤ)≤q:=by exact_mod_cast o.base.hq
  have ha:=o.pos
  have hcap:=o.source.om_cap w o.mem
  have hx:=o.source.om_le_X o.mem
  have hsm:=o.source.small
  have he1 : (e:ℤ)≤1:=by exact_mod_cast o.base.he
  have hlines:(q:ℤ)≤(((W₀).biUnion E).card:ℤ):=by
    nlinarith [mul_nonneg (show (0:ℤ)≤a₀-1 by omega) (show (0:ℤ)≤(q:ℤ)-a₀ by omega)]
  have htail:X₀+2≤(q:ℤ)^2-(T₀).card:=by omega
  have hprod:=mul_le_mul hlines htail (by omega) (by positivity)
  have hdiff:=mul_nonneg (show (0:ℤ)≤(q:ℤ)-2 by omega) (sub_nonneg.mpr hx)
  nlinarith

end Ovl

/-- Local positive overlap, with an arbitrary strictly positive omission. -/
theorem overlap_left {q e : ℕ} {B : J→Finset P} (h : Base q e B)
    {x y w : P} {S : Finset P} {LL : Finset (Finset J)}
    (s : Source q B x y S LL) (hw : w∈S)
    (hp : 0<om q B (link B x y) w) :
    n q<((link B x w).card:ℤ) := by
  have hxw:x≠w:=by
    intro he;subst w
    unfold om at hp;rw [sig_left,s.tight] at hp;omega
  have hn:=h.pair_min x w hxw
  by_contra! H
  exact Ovl.pooled ⟨h,s,hw,hp,le_antisymm H hn⟩

theorem overlap {q e : ℕ} {B : J→Finset P} (h : Base q e B)
    {x y w : P} {S : Finset P} {LL : Finset (Finset J)}
    (s : Source q B x y S LL) (hw : w∈S)
    (hp : 0<om q B (link B x y) w) :
    n q<((link B x w).card:ℤ) ∧ n q<((link B y w).card:ℤ) := by
  refine ⟨overlap_left h s hw hp,?_⟩
  have s' : Source q B y x S LL :=
    ⟨Ne.symm s.ne, by rw [link_comm B y x];exact s.tight,
    s.right,s.left,s.selected_card,
    by rw [link_comm B y x];exact s.small,
    fun z hz=>by rw [link_comm B y x];exact s.om_cap z hz,
    by rw [link_comm B y x];exact s.lines_eq,
    s.meet,fun i hi=>by rw [link_comm B y x] at hi;exact s.degree i hi⟩
  exact overlap_left h s' hw (by rwa [link_comm B y x])

#print axioms Source.multiplicity
#print axioms Ovl.budget
#print axioms Ovl.pooled
#print axioms overlap
end
end DotLean003.UnifiedOverlap
