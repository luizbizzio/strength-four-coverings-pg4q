import DotLean003.FinalAllocationBalance
import DotLean003.SignedCoreFacts
import DotLean003.SourcePolynomial
import DotLean003.UnitWitness
namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
variable {q : ℕ}

def sources (B : Spectral.Family q) : Finset (Finset (Spectral.Pt q)) :=
  (tight B).filter (fun p=>0<localDeviation B p)

theorem sources_data (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (hp : p∈sources B) : p.card=2 ∧ (through B p).card=r q ∧ 0<localDeviation B p := by
  have hT := (mem_filter.mp hp).1
  exact ⟨(mem_powersetCard.mp (mem_filter.mp hT).1).2,(mem_filter.mp hT).2,
    (mem_filter.mp hp).2⟩

theorem triple_signature_min (hq : 4≤q) (B : Spectral.Family q)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p.card=2) :
    ∀ z∈(univ\p),q+1≤(Signed.linkSignature B p z).card := by
  intro z hz
  exact triple_min (by omega : 3≤q) cover _ (by
    rw [card_insert_of_not_mem (mem_sdiff.mp hz).2,hp])

structure Selected (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) where
  T : Finset (Spectral.Pt q)
  X : ℕ
  outside : T⊆univ\p
  count : T.card=q-1
  sum : (∑ z∈T,(r q-(through B (insert z p)).card))=X
  tail : (∑ z∈(univ\p)\T,((through B (insert z p)).card-(q+1)))=q+1+X
  cap4 : q=4→X≤3
  cap5 : q=5→X≤2
  cap6 : 6≤q→X≤1
  single3 : X=3→∃ z∈T,r q-(through B (insert z p)).card=3
  polynom : localDeviation B p≤Allocation.poly (q:ℝ) (X:ℝ)

theorem selected_exists (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B) : Nonempty (Selected B p) := by
  obtain ⟨hpc,ht,hd⟩ := sources_data B p hp
  have hmin := triple_signature_min hq B cover p hpc
  have hdZ : 0≤Signed.orderedLinkDeviation B p := by
    have hh := Signed.ordered_link_deviation_real B p
    change 0<Spectral.d B (through B p) at hd
    have hh' : (0:ℝ)≤(Signed.orderedLinkDeviation B p:ℝ) := by linarith
    exact_mod_cast hh'
  obtain ⟨T,X,hTO,hTc,hX,hTail,h4,h5,h6,h3⟩ :=
    Signed.actual_concentrated_selection hq B h p hpc ht hdZ hmin
  exact ⟨⟨T,X,hTO,hTc,hX,hTail,h4,h5,h6,h3,
    Compression.actual_source_polynomial_bound hq B h cover p T hpc ht hTO hTc X hX hTail⟩⟩

theorem selected_zero_gives_core (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B) (s : Selected B p) (hz : s.X=0) :
    (Allocation.commonPoints B (through B p)).card=q+1 := by
  obtain ⟨hpc,ht,hd⟩ := sources_data B p hp
  have hmin := triple_signature_min hq B cover p hpc
  have hdZ : 0≤Signed.orderedLinkDeviation B p := by
    have hh := Signed.ordered_link_deviation_real B p
    change 0<Spectral.d B (through B p) at hd
    exact_mod_cast (show (0:ℝ)≤(Signed.orderedLinkDeviation B p:ℝ) by linarith)
  have hm := s.sum
  have htail := s.tail
  rw [hz] at hm htail
  simp only [add_zero] at htail
  exact (Signed.actual_core_common_from_cover hq B h cover p s.T hpc ht hdZ hmin
    s.outside s.count hm htail).2.1

structure Chosen (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) extends Selected B p where
  w : Spectral.Pt q
  h : ℕ
  selected : w∈T
  omission : r q-(through B (insert w p)).card=h
  positive : 0<h
  minimum : ∀ z∈T,0<r q-(through B (insert z p)).card →
    h≤r q-(through B (insert z p)).card

theorem finite_minimum {β : Type*} [DecidableEq β] (s : Finset β) (f : β→ℕ)
    (hne : s.Nonempty) : ∃ x∈s,∀ y∈s,f x≤f y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (by simpa using hne)
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,hmin⟩ := ih hs
      by_cases hax : f a≤f x
      · refine ⟨a,mem_insert_self _ _,?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact le_rfl
        · exact hax.trans (hmin y hy)
      · refine ⟨x,mem_insert_of_mem hx,?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact le_of_lt (lt_of_not_ge hax)
        · exact hmin y hy
    · have he : s=∅ := not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨a,by simp,by simp⟩

theorem chosen_exists (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B)
    (hcore : (Allocation.commonPoints B (through B p)).card≠q+1) :
    Nonempty (Chosen B p) := by
  obtain ⟨s⟩ := selected_exists hq B h cover p hp
  let f : Spectral.Pt q→ℕ := fun z=>r q-(through B (insert z p)).card
  let u := s.T.filter (fun z=>0<f z)
  have hxp : 0<s.X := by
    by_contra! hn
    exact hcore (selected_zero_gives_core hq B h cover p hp s (by omega))
  have hu : u.Nonempty := by
    by_contra hn
    have hz : ∀ z∈s.T,f z=0 := by
      intro z hz
      by_contra hne
      exact hn ⟨z,mem_filter.mpr ⟨hz,by omega⟩⟩
    have hs : ∑ z∈s.T,f z=0 := sum_eq_zero hz
    have hsum := s.sum
    change ∑ z∈s.T,f z=s.X at hsum
    omega
  obtain ⟨w,hw,hmin⟩ := finite_minimum u f hu
  exact ⟨⟨s,w,f w,(mem_filter.mp hw).1,rfl,(mem_filter.mp hw).2,
    fun z hz hp=>hmin z (mem_filter.mpr ⟨hz,hp⟩)⟩⟩

/-- Every source is assigned once: a core shares among all its positive
pairs, or one minimum-omission selected point defines the two recipients
or a single chosen tight side. No source is reused under the opposite
orientation. -/
inductive Route (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) where
  | core (common : (Allocation.commonPoints B (through B p)).card=q+1)
  | transfer (s : Chosen B p) (x y : Spectral.Pt q) (xy : x≠y)
      (pair : p={x,y})
      (noncore : (Allocation.commonPoints B (through B p)).card≠q+1)
      (posx : r q<(through B ({x,s.w}:Finset (Spectral.Pt q))).card)
      (posy : r q<(through B ({y,s.w}:Finset (Spectral.Pt q))).card)
  | cross (s : Chosen B p) (x y : Spectral.Pt q) (xy : x≠y)
      (pair : p={x,y})
      (noncore : (Allocation.commonPoints B (through B p)).card≠q+1)
      (tightx : (through B ({x,s.w}:Finset (Spectral.Pt q))).card=r q)

theorem route_exists (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B) : Nonempty (Route B p) := by
  classical
  by_cases hc : (Allocation.commonPoints B (through B p)).card=q+1
  · exact ⟨Route.core hc⟩
  obtain ⟨s⟩ := chosen_exists hq B h cover p hp hc
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (sources_data B p hp).1
  have hw : s.w∉p := (mem_sdiff.mp (s.outside s.selected)).2
  have hx : x∈p := by rw [he]; simp
  have hy : y∈p := by rw [he]; simp
  have hxw : x≠s.w := by
    intro hn
    exact hw (hn ▸ hx)
  have hyw : y≠s.w := by
    intro hn
    exact hw (hn ▸ hy)
  by_cases hposx : r q<(through B ({x,s.w}:Finset (Spectral.Pt q))).card
  · by_cases hposy : r q<(through B ({y,s.w}:Finset (Spectral.Pt q))).card
    · exact ⟨Route.transfer s x y hxy he hc hposx hposy⟩
    · have hm := h.pairMin y s.w hyw
      have ht : (through B ({y,s.w}:Finset (Spectral.Pt q))).card=r q := by omega
      exact ⟨Route.cross s y x hxy.symm (by rw [he,pair_comm]) hc ht⟩
  · have hm := h.pairMin x s.w hxw
    have ht : (through B ({x,s.w}:Finset (Spectral.Pt q))).card=r q := by omega
    exact ⟨Route.cross s x y hxy he hc ht⟩

noncomputable def routeFor (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (p : ↥(sources B)) : Route B p.val :=
  Classical.choice (route_exists hq B h cover p.val p.property)

#print axioms route_exists
end
end DotLean003.FinalAllocation
