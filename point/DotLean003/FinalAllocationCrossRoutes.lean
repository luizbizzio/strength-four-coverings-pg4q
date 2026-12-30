import DotLean003.FinalAllocationSelections
import DotLean003.AllocationTightOverlap
import DotLean003.AllocationEdgeClosure
namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
variable {q : ℕ}

def omitted (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x : Spectral.Pt q) : Finset (Spectral.Pt q) :=
  through B p \ through B ({x,s.w}:Finset (Spectral.Pt q))
def otherOmitted (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x : Spectral.Pt q) : Finset (Spectral.Pt q) :=
  through B ({x,s.w}:Finset (Spectral.Pt q)) \ through B p
def crossEdges (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x : Spectral.Pt q) : Finset (Finset (Spectral.Pt q)) :=
  ((omitted B p s x).product (otherOmitted B p s x)).image (fun ij=>{ij.1,ij.2})

theorem selected_params (hq : 4≤q) (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) : s.h≤s.X ∧ s.X≤3 ∧ (s.h=1→s.X≤2) ∧ (2≤s.h→s.X=s.h) := by
  obtain ⟨h1,h2,h3,h4,_,_,_⟩ := Compression.full_signature_counts s.T
    (fun z=>r q-(through B (insert z p)).card) q s.X s.h hq s.count s.sum
    s.w s.selected s.omission s.positive s.minimum s.cap4 s.cap5 s.cap6 s.single3
  exact ⟨h1,h2,h3,h4⟩

theorem source_dev_cap (hq : 4≤q) (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) : localDeviation B p≤Compression.sourceCap q s.h := by
  obtain ⟨h1,_,h3,h4⟩ := selected_params hq B p s
  exact Compression.sourceCap_from_poly q s.h s.X _ hq s.positive h1 h3 h4
    s.cap4 s.cap5 s.cap6 s.polynom

theorem selected_missing_count (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (ht : (through B p).card=r q) (s : Selected B p) :
    ∑ i∈through B p,(((p∪s.T)\B i).card:ℝ)=(s.X:ℝ) := by
  classical
  let C := through B p
  have hsumN : ∑ i∈C,((p∪s.T)\B i).card=s.X := by
    calc
      _ = ∑ i∈C,∑ z∈s.T,if z∉B i then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro i hi
        have hpB : p⊆B i := (mem_filter.mp hi).2
        have he : (p∪s.T)\B i = s.T.filter (fun z=>z∉B i) := by
          ext z
          simp only [mem_sdiff,mem_union,mem_filter]
          constructor
          · rintro ⟨hz,hn⟩
            exact ⟨hz.resolve_left (fun hp=>hn (hpB hp)),hn⟩
          · intro hz
            exact ⟨Or.inr hz.1,hz.2⟩
        rw [he,←sum_filter]
        simp
      _ = ∑ z∈s.T,∑ i∈C,if z∉B i then (1:ℕ) else 0 := by rw [sum_comm]
      _ = ∑ z∈s.T,(r q-(through B (insert z p)).card) := by
        apply sum_congr rfl
        intro z hz
        have hfilter : C.filter (fun i=>z∉B i)=C\through B (insert z p) := by
          ext i
          simp only [C,through,mem_filter,mem_univ,true_and,mem_sdiff,insert_subset_iff]
          tauto
        rw [←sum_filter,hfilter]
        simp [card_sdiff (through_mono B (subset_insert _ _)),C,ht]
      _ = _ := s.sum
  exact_mod_cast hsumN

theorem through_pair_link_inter (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (x y w : Spectral.Pt q) (hp : p={x,y}) :
    through B (insert w p)=through B p∩through B ({x,w}:Finset (Spectral.Pt q)) := by
  rw [hp]
  ext i
  simp only [through,mem_filter,mem_univ,true_and,mem_inter,insert_subset_iff,
    singleton_subset_iff]
  tauto

theorem cross_disjoint (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x : Spectral.Pt q) :
    Disjoint (omitted B p s x) (otherOmitted B p s x) := by
  apply disjoint_left.mpr
  intro i hi hj
  exact (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1

theorem cross_image_injective (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x : Spectral.Pt q) :
    ∀ a∈(omitted B p s x).product (otherOmitted B p s x),
      ∀ b∈(omitted B p s x).product (otherOmitted B p s x),
      ({a.1,a.2}:Finset (Spectral.Pt q))={b.1,b.2}→a=b := by
  let A := omitted B p s x
  let J := otherOmitted B p s x
  have hdis := disjoint_left.mp (cross_disjoint B p s x)
  rintro ⟨i,j⟩ hi ⟨i',j'⟩ hj he
  obtain ⟨hiA,hjJ⟩ := mem_product.mp hi
  obtain ⟨hiA',hjJ'⟩ := mem_product.mp hj
  have hm : i∈({i',j'}:Finset (Spectral.Pt q)) := by rw [←he]; simp
  have e1 : i=i' := by
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with hm|hm
    · exact hm
    · exact False.elim (hdis hiA (hm.symm ▸ hjJ'))
  subst i'
  have hm2 : j∈({i,j'}:Finset (Spectral.Pt q)) := by rw [←he]; simp
  simp only [mem_insert,mem_singleton] at hm2
  have e2 : j=j' := hm2.resolve_left (fun h=>hdis hiA (h ▸ hjJ))
  simp [e2]

theorem cross_edges_pairs (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x : Spectral.Pt q) : crossEdges B p s x⊆pairs := by
  intro e he
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have hn : i≠j := fun hn=>disjoint_left.mp (cross_disjoint B p s x) hi (hn.symm ▸ hj)
  simp [pairs,hn]

theorem cross_sizes (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x y : Spectral.Pt q)
    (hp : p={x,y}) (ht : (through B p).card=r q)
    (htx : (through B ({x,s.w}:Finset (Spectral.Pt q))).card=r q) :
    (omitted B p s x).card=s.h ∧ (otherOmitted B p s x).card=s.h ∧
      (crossEdges B p s x).card=s.h*s.h := by
  have hU := through_pair_link_inter B p x y s.w hp
  have hh := s.omission
  rw [hU] at hh
  have ha : (omitted B p s x).card=s.h := by
    unfold omitted
    have he : through B p\through B ({x,s.w}:Finset (Spectral.Pt q)) =
        through B p\(through B p∩through B ({x,s.w}:Finset (Spectral.Pt q))) := by
      ext i; simp <;> tauto
    rw [he,card_sdiff inter_subset_left,ht,hh]
  have hj : (otherOmitted B p s x).card=s.h := by
    unfold otherOmitted
    have he : through B ({x,s.w}:Finset (Spectral.Pt q))\through B p =
        through B ({x,s.w}:Finset (Spectral.Pt q))\
          (through B p∩through B ({x,s.w}:Finset (Spectral.Pt q))) := by
      ext i; simp <;> tauto
    rw [he,card_sdiff inter_subset_right,htx,hh]
  refine ⟨ha,hj,?_⟩
  unfold crossEdges
  rw [card_image_of_injOn (cross_image_injective B p s x)]
  calc
    _ = (omitted B p s x).card*(otherOmitted B p s x).card := card_product _ _
    _ = _ := by rw [ha,hj]

theorem cross_dev_sum (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (s : Chosen B p) (x : Spectral.Pt q) :
    (∑ e∈crossEdges B p s x,(edgeDev B e:ℝ)) =
      ∑ i∈omitted B p s x,∑ j∈otherOmitted B p s x,(((B i∩B j).card:ℝ)-(r q:ℝ)) := by
  unfold crossEdges
  rw [sum_image (cross_image_injective B p s x)]
  change (∑ a∈(omitted B p s x).product (otherOmitted B p s x),
      (edgeDev B ({a.1,a.2}:Finset (Spectral.Pt q)):ℝ)) = _
  refine (Finset.sum_product' (omitted B p s x) (otherOmitted B p s x)
    (fun i j=>(edgeDev B ({i,j}:Finset (Spectral.Pt q)):ℝ))).trans ?_
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  unfold edgeDev
  rw [common_pair_eq_inter]
  push_cast <;> rfl

/-- The actual cross branch satisfies exactly one of the three eligible
edge-allocation table types, using the fully counted retained omissions. -/
theorem cross_route_type (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B)
    (s : Chosen B p) (x y : Spectral.Pt q) (hxy : x≠y) (he : p={x,y})
    (htx : (through B ({x,s.w}:Finset (Spectral.Pt q))).card=r q) :
    (((q:ℝ)=4) ∧ (crossEdges B p s x).card=4 ∧ localDeviation B p≤7 ∧
      75≤∑ e∈crossEdges B p s x,(edgeDev B e:ℝ)) ∨
    (((q:ℝ)=4) ∧ (crossEdges B p s x).card=9 ∧ localDeviation B p≤1 ∧
      55≤∑ e∈crossEdges B p s x,(edgeDev B e:ℝ)) ∨
    (((q:ℝ)=5) ∧ (crossEdges B p s x).card=4 ∧ localDeviation B p≤2 ∧
      174≤∑ e∈crossEdges B p s x,(edgeDev B e:ℝ)) := by
  classical
  obtain ⟨hpc,ht,hd⟩ := sources_data B p hp
  obtain ⟨hH,hX,h1,h2⟩ := selected_params hq B p s
  obtain ⟨ha,hj,hec⟩ := cross_sizes B p s x y he ht htx
  let C := through B p
  let R := through B ({x,s.w}:Finset (Spectral.Pt q))
  let U := C∩R
  let S := p∪s.T
  have hUeq : through B (insert s.w p)=U := through_pair_link_inter B p x y s.w he
  have hUcap : U.card≤r q := by
    have hh := card_le_card (show U⊆C from inter_subset_left)
    change U.card≤(through B p).card at hh
    rwa [ht] at hh
  have hrad : (r q:ℝ)=Allocation.rad (q:ℝ) := by unfold r Allocation.rad; push_cast; ring
  have hUc : (U.card:ℝ)=Allocation.rad (q:ℝ)-(s.h:ℝ) := by
    have hh := s.omission
    rw [hUeq] at hh
    have hh' : (r q:ℝ)=(U.card:ℝ)+(s.h:ℝ) := by
      exact_mod_cast (show r q=U.card+s.h by omega)
    linarith only [hh',hrad]
  have hblock : (k q:ℝ)=Allocation.block (q:ℝ) := by
    unfold k Allocation.block
    push_cast
    rw [hrad]
  have hvol : (v q:ℝ)=Allocation.vol (q:ℝ) := by
    unfold v Allocation.vol
    push_cast
    rw [hblock]
  have hsdis : Disjoint p s.T := disjoint_left.mpr
    (fun z hz hzT=>(mem_sdiff.mp (s.outside hzT)).2 hz)
  have hS : S.card=q+1 := by
    rw [card_union_of_disjoint hsdis,hpc,s.count]
    omega
  have hwS : s.w∈S := mem_union.mpr (Or.inr s.selected)
  have hxS : x∈S := mem_union.mpr (Or.inl (by simp [he]))
  have hyS : y∈S := mem_union.mpr (Or.inl (by simp [he]))
  have hxw : x≠s.w := by
    intro hh
    exact (mem_sdiff.mp (s.outside s.selected)).2 (by simp [he,←hh])
  have hminC : ∀ z∉S,q+1≤(Allocation.labelSet B {x,y,z}).card := by
    intro z hz
    have hxz : x≠z := fun hh=>hz (hh ▸ hxS)
    have hyz : y≠z := fun hh=>hz (hh ▸ hyS)
    exact triple_min (by omega : 3≤q) cover _ (by simp [hxy,hxz,hyz])
  have hminR : ∀ z∉S,q+1≤(Allocation.labelSet B {x,s.w,z}).card := by
    intro z hz
    have hxz : x≠z := fun hh=>hz (hh ▸ hxS)
    have hwz : s.w≠z := fun hh=>hz (hh ▸ hwS)
    exact triple_min (by omega : 3≤q) cover _ (by simp [hxw,hxz,hwz])
  have hm := selected_missing_count B p ht s.toSelected
  have hmiss : (∑ i∈Allocation.labelSet B {x,y},((S\B i).card:ℝ))≤s.X := by
    change ∑ i∈through B {x,y},((S\B i).card:ℝ)≤_
    rw [←he]
    exact hm.le
  have hC : ((Allocation.labelSet B {x,y}).card:ℝ)=Allocation.rad (q:ℝ) := by
    change ((through B {x,y}).card:ℝ)=_
    rw [←he,ht,hrad]
  have hR : ((Allocation.labelSet B {x,s.w}).card:ℝ)=Allocation.rad (q:ℝ) := by
    change ((through B {x,s.w}).card:ℝ)=_
    rw [htx,hrad]
  have hU' : (((Allocation.labelSet B {x,y})∩(Allocation.labelSet B {x,s.w})).card:ℝ)=Allocation.rad (q:ℝ)-(s.h:ℝ) := by
    change (((through B {x,y})∩(through B {x,s.w})).card:ℝ)=_
    rw [←he]
    exact hUc
  have hcross := Allocation.tight_link_cross_bound B S x y s.w (q:ℝ) (s.h:ℝ)
    (s.X:ℝ) (q+1) (k q) (by unfold Allocation.ell; push_cast; ring) hblock
    (by rw [hS]; unfold Allocation.ell; push_cast; ring)
    (by simp [Spectral.Pt,hvol]) hC hR hU' hwS hxS h.uniform hmiss hminC hminR
  -- The disjoint differences are unchanged by first intersecting the links.
  have hA' : C\(C∩R)=omitted B p s x := by unfold omitted; ext i; simp [C,R] <;> tauto
  have hJ' : R\(C∩R)=otherOmitted B p s x := by unfold otherOmitted; ext i; simp [C,R] <;> tauto
  change Allocation.crossBound (q:ℝ) (s.h:ℝ) (s.X:ℝ) ≤
    ∑ i∈(through B {x,y})\((through B {x,y})∩(through B {x,s.w})),
      ∑ j∈(through B {x,s.w})\((through B {x,y})∩(through B {x,s.w})),
      (((B i∩B j).card:ℝ)-Allocation.rad (q:ℝ)) at hcross
  rw [←he,←hrad] at hcross
  change Allocation.crossBound (q:ℝ) (s.h:ℝ) (s.X:ℝ) ≤
    ∑ i∈C\(C∩R),∑ j∈R\(C∩R),(((B i∩B j).card:ℝ)-(r q:ℝ)) at hcross
  rw [hA',hJ'] at hcross
  have hh2 : 2≤s.h := by
    by_contra! hn
    have hh1 : s.h=1 := by have hp := s.positive; omega
    have hX2 := h1 hh1
    have hspect (i : Spectral.Pt q) (hi : i∈omitted B p s x)
        (j : Spectral.Pt q) (hj : j∈otherOmitted B p s x) :
        (((B i∩B j).card:ℝ)-Allocation.rad (q:ℝ))≤Allocation.rad (q:ℝ) := by
      have hne : i≠j := fun hh=>disjoint_left.mp (cross_disjoint B p s x) hi (hh.symm ▸ hj)
      have hspec := Spectral.pair_deviation_entry_bound hq B h i j hne
      simpa [Spectral.Delta,hne,hrad] using hspec
    rw [hh1] at ha hj hcross
    norm_num only [Nat.cast_one] at hcross
    rw [hrad] at hcross
    exact Allocation.no_tight_single_overlap B _ _ (q:ℝ) (s.X:ℝ)
      (by exact_mod_cast hq) (by exact_mod_cast hX2) ha hj hcross hspect
  have hXh := h2 hh2
  rw [←cross_dev_sum B p s x] at hcross
  have hdev := source_dev_cap hq B p s
  by_cases hq4 : q=4
  · have hc : s.h=2 ∨ s.h=3 := by omega
    rcases hc with hh|hh
    · exact Or.inl ⟨by exact_mod_cast hq4,by rw [hec,hh],
        by simpa [Compression.sourceCap,hq4,hh] using hdev,
        by simpa [hq4,hh,hXh,Allocation.cross_four_two] using hcross⟩
    · exact Or.inr (Or.inl ⟨by exact_mod_cast hq4,by rw [hec,hh],
        by simpa [Compression.sourceCap,hq4,hh] using hdev,
        by simpa [hq4,hh,hXh,Allocation.cross_four_three] using hcross⟩)
  · by_cases hq5 : q=5
    · have hc := s.cap5 hq5
      have hh : s.h=2 := by omega
      exact Or.inr (Or.inr ⟨by exact_mod_cast hq5,by rw [hec,hh],
        by simpa [Compression.sourceCap,hq5,hh] using hdev,
        by simpa [hq5,hh,hXh,Allocation.cross_five_two] using hcross⟩)
    · have hc := s.cap6 (by omega)
      omega

#print axioms cross_route_type
end
end DotLean003.FinalAllocation
