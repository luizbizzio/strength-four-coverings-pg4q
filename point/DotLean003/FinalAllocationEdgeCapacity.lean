import DotLean003.FinalAllocationMass
import DotLean003.FinalAllocationSlack
namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
variable {q : ℕ}

def routeEdges (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (R : Route B p) : Finset (Finset (Spectral.Pt q)) :=
  match R with
  | .core _ => ∅
  | .transfer _ _ _ _ _ _ _ _ => ∅
  | .cross s x _ _ _ _ _ => crossEdges B p s x

def routeX (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) (R : Route B p)
    (default : Spectral.Pt q) : Spectral.Pt q :=
  match R with
  | .core _ => default
  | .transfer _ x _ _ _ _ _ _ => x
  | .cross _ x _ _ _ _ _ => x

def routeY (B : Spectral.Family q) (p : Finset (Spectral.Pt q)) (R : Route B p)
    (default : Spectral.Pt q) : Spectral.Pt q :=
  match R with
  | .core _ => default
  | .transfer _ _ y _ _ _ _ _ => y
  | .cross _ _ y _ _ _ _ => y

theorem edgeOut_as_allocation (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (R : Route B p) (e : Finset (Spectral.Pt q)) :
    edgeOut B p R e =
      Allocation.allocation (routeEdges B p R) (fun z=>Allocation.positiveWeight (edgeDev B z))
        (localDeviation B p) e := by
  cases R <;> simp [edgeOut,routeEdges,Allocation.allocation]

theorem oriented_cross_recipient (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (R : Route B p) (i j : Spectral.Pt q) (hne : i≠j)
    (he : ({i,j}:Finset (Spectral.Pt q))∈routeEdges B p R) :
    p={routeX B p R i,routeY B p R i} ∧
    routeX B p R i∈B i∩B j ∧
    (routeY B p R i∈B i\B j ∨ routeY B p R i∈B j\B i) := by
  cases R with
  | core hc => simp [routeEdges] at he
  | transfer s x y hxy hp hnc hx hy => simp [routeEdges] at he
  | cross s x y hxy hp hnc htx =>
    change ({i,j}:Finset (Spectral.Pt q))∈crossEdges B p s x at he
    obtain ⟨⟨a,b⟩,hab,heq⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have haP : p⊆B a := (mem_filter.mp (mem_sdiff.mp ha).1).2
    have hbR : ({x,s.w}:Finset (Spectral.Pt q))⊆B b :=
      (mem_filter.mp (mem_sdiff.mp hb).1).2
    have hxA : x∈B a := haP (by simp [hp])
    have hyA : y∈B a := haP (by simp [hp])
    have hxB : x∈B b := hbR (by simp)
    have hyBn : y∉B b := by
      intro hh
      have hsub : p⊆B b := by
        intro z hz
        rw [hp] at hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl <;> assumption
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,hsub⟩)
    change p={x,y} ∧ x∈B i∩B j ∧ (y∈B i\B j∨y∈B j\B i)
    refine ⟨hp,?_⟩
    change ({a,b}:Finset (Spectral.Pt q))={i,j} at heq
    have hai : a=i∨a=j := by
      have hm : a∈({i,j}:Finset (Spectral.Pt q)) := by rw [←heq]; simp
      simpa using hm
    rcases hai with rfl|rfl
    · have hbj : b=j := by
        have hm : j∈({a,b}:Finset (Spectral.Pt q)) := by rw [heq]; simp
        simp only [mem_insert,mem_singleton] at hm
        exact (hm.resolve_left hne.symm).symm
      subst b
      exact ⟨mem_inter.mpr ⟨hxA,hxB⟩,Or.inl (mem_sdiff.mpr ⟨hyA,hyBn⟩)⟩
    · have hbi : b=i := by
        have hm : i∈({a,b}:Finset (Spectral.Pt q)) := by rw [heq]; simp
        simp only [mem_insert,mem_singleton] at hm
        exact (hm.resolve_left hne).symm
      subst b
      exact ⟨mem_inter.mpr ⟨hxB,hxA⟩,Or.inr (mem_sdiff.mpr ⟨hyA,hyBn⟩)⟩

def edgeUses (B : Spectral.Family q) (R : Plan B) (e : Finset (Spectral.Pt q)) :
    Finset ↥(sources B) :=
  (sources B).attach.filter (fun p=>e∈routeEdges B p.val (R p))

/-- Joint orientation count for the actual single-valued source plan. -/
theorem edge_uses_count (B : Spectral.Family q) (h : Spectral.Regular q B)
    (R : Plan B) (e : Finset (Spectral.Pt q)) (he : e∈pairs) :
    ((edgeUses B R e).card:ℝ)≤(k q:ℝ)^2/2 := by
  classical
  obtain ⟨i,j,hne,heq⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  subst e
  let E := edgeUses B R {i,j}
  let X (p : ↥(sources B)) := routeX B p.val (R p) i
  let Y (p : ↥(sources B)) := routeY B p.val (R p) i
  let S := E.filter (fun p=>Y p∈B i\B j)
  let T := E\S
  have hData (p : ↥(sources B)) (hp : p∈E) :
      p.val={X p,Y p} ∧ X p∈B i∩B j ∧ (Y p∈B i\B j∨Y p∈B j\B i) :=
    oriented_cross_recipient B p.val (R p) i j hne (mem_filter.mp hp).2
  let f : ↥(sources B)→Spectral.Pt q×Spectral.Pt q := fun p=>(X p,Y p)
  have hinj : ∀ a∈E,∀ b∈E,f a=f b→a=b := by
    intro a ha b hb ee
    apply Subtype.ext
    have hx : X a=X b := congrArg Prod.fst ee
    have hy : Y a=Y b := congrArg Prod.snd ee
    rw [(hData a ha).1,(hData b hb).1,hx,hy]
  have hS : S.image f⊆(B i∩B j).product (B i\B j) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨(hData p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩
  have hT : T.image f⊆(B i∩B j).product (B j\B i) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hE,hno⟩ := mem_sdiff.mp hp
    have hP : Y p∈B j\B i :=
      (hData p hE).2.2.resolve_left (fun hy=>hno (mem_filter.mpr ⟨hE,hy⟩))
    exact mem_product.mpr ⟨(hData p hE).2.1,hP⟩
  have hs := card_le_card hS
  have ht := card_le_card hT
  rw [card_image_of_injOn (fun a ha b hb=>hinj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)] at hs
  rw [card_image_of_injOn (fun a ha b hb=>hinj a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)] at ht
  have hs' := hs.trans_eq (card_product (B i∩B j) (B i\B j))
  have ht' := ht.trans_eq (card_product (B i∩B j) (B j\B i))

  let u := (B i∩B j).card
  have hei : B i\B j=B i\(B i∩B j) := by ext z; simp <;> tauto
  have hej : B j\B i=B j\(B i∩B j) := by ext z; simp <;> tauto
  have hiCard : (B i\B j).card=k q-u := by
    rw [hei,card_sdiff inter_subset_left,h.uniform i]
  have hjCard : (B j\B i).card=k q-u := by
    rw [hej,card_sdiff inter_subset_right,h.uniform j]
  rw [hiCard] at hs'
  rw [hjCard] at ht'
  change S.card≤u*(k q-u) at hs'
  change T.card≤u*(k q-u) at ht'
  have hu : u≤k q := by
    have hh := card_le_card (inter_subset_left : B i∩B j⊆B i)
    rwa [h.uniform i] at hh
  have hpartition : S.card+T.card=E.card := by
    unfold T
    rw [card_sdiff (show S⊆E from filter_subset _ _)]
    have hh := card_le_card (show S⊆E from filter_subset _ _)
    omega
  have hc : E.card≤2*(u*(k q-u)) := by omega
  have hcR : (E.card:ℝ)≤((2*(u*(k q-u)):ℕ):ℝ) := by exact_mod_cast hc
  push_cast [Nat.cast_sub hu] at hcR
  have hb := Allocation.orientation_slots_bound (u:ℝ) (k q:ℝ)
  exact hcR.trans (by nlinarith only [hb])

theorem edge_incoming_only_uses (B : Spectral.Family q) (R : Plan B)
    (e : Finset (Spectral.Pt q)) :
    edgeIncoming B R e =
      ∑ p∈edgeUses B R e,Allocation.allocation (routeEdges B p.val (R p))
        (fun z=>Allocation.positiveWeight (edgeDev B z)) (localDeviation B p.val) e := by
  unfold edgeIncoming
  simp_rw [edgeOut_as_allocation]
  symm
  apply sum_subset (filter_subset _ _)
  intro p hp hn
  have hno : e∉routeEdges B p.val (R p) := fun he=>hn (mem_filter.mpr ⟨hp,he⟩)
  simp [Allocation.allocation,hno]

theorem edge_incoming_positive_strict (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (R : Plan B) (e : Finset (Spectral.Pt q)) (he : e∈pairs) (hdev : 2≤edgeDev B e) :
    edgeIncoming B R e<edgeCap B e := by
  classical
  rw [edge_incoming_only_uses,edgeCap_formula]
  have hblock : Allocation.block (q:ℝ)=(k q:ℝ) := by unfold Allocation.block Allocation.rad k r; push_cast; ring
  have hrad : Allocation.rad (q:ℝ)=(r q:ℝ) := by unfold Allocation.rad r; push_cast; ring
  rw [←hrad]
  apply Allocation.edge_incoming_strict (q:ℝ) (by exact_mod_cast hq)
    (edgeUses B R e) (fun p=>routeEdges B p.val (R p)) (edgeDev B)
    (fun p=>localDeviation B p.val)
  · rw [hblock]
    exact edge_uses_count B h R e he
  · exact fun p _=>(sources_data B p.val p.property).2.2.le
  · intro p hp
    have hm := (mem_filter.mp hp).2
    generalize hroute : R p=rr at hm ⊢
    cases rr with
    | core hc => simp [routeEdges] at hm
    | transfer s x y hxy he hnc hx hy => simp [routeEdges] at hm
    | cross s x y hxy he hnc htx =>
      exact cross_route_type hq B h cover p.val p.property s x y hxy he htx
  · exact hdev
  · exact fun p hp=>(mem_filter.mp hp).2

theorem edge_incoming_small_zero (B : Spectral.Family q) (R : Plan B)
    (e : Finset (Spectral.Pt q)) (he : edgeDev B e<2) :
    edgeIncoming B R e=0 := by
  unfold edgeIncoming
  apply sum_eq_zero
  intro p hp
  rw [edgeOut_as_allocation]
  exact Allocation.edge_allocation_zero_if_small _ _ _ _ he

theorem actual_edge_capacity (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B) (R : Plan B) :
    (∀ e∈pairs,edgeIncoming B R e≤edgeCap B e) ∧
    (∀ e∈pairs,edgeDev B e≠0→edgeDev B e≠1→edgeIncoming B R e<edgeCap B e) := by
  have hneg (e : Finset (Spectral.Pt q)) (he : edgeDev B e<0) :
      edgeIncoming B R e<edgeCap B e := by
    rw [edge_incoming_small_zero B R e (by omega),edgeCap_formula]
    apply Allocation.neg_dev_remainder_strict he (by
      have hR := r_pos q
      exact_mod_cast hR)
    unfold edgeDev
    push_cast
    have hc : 0≤((Allocation.commonPoints B e).card:ℝ) := by positivity
    linarith
  constructor
  · intro e he
    by_cases hN : edgeDev B e<0
    · exact (hneg e hN).le
    · by_cases hP : 2≤edgeDev B e
      · exact (edge_incoming_positive_strict hq B h cover R e he hP).le
      · have h01 : edgeDev B e=0∨edgeDev B e=1 := by omega
        rw [edge_incoming_small_zero B R e (by omega),edgeCap_formula]
        rcases h01 with hh|hh <;> rw [hh] <;> norm_num [Allocation.T]
  · intro e he h0 h1
    by_cases hn : edgeDev B e<0
    · exact hneg e hn
    · exact edge_incoming_positive_strict hq B h cover R e he (by omega)

#print axioms edge_uses_count
#print axioms actual_edge_capacity
end
end DotLean003.FinalAllocation
