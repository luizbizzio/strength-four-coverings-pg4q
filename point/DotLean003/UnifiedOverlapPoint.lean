/- Author: James Sealtiel. Lean code prepared with Dot. Point-deletion adapter.
   No final covering impossibility or block-pair allocation imports. -/
import DotLean003.UnifiedOverlapLocal
import DotLean003.FinalAllocationSelections
import DotLean003.SignedPlaneRecovery

open Finset DotLean002
open scoped BigOperators
namespace DotLean003.UnifiedOverlap.PointAdapter
noncomputable section
variable {q : ℕ}
local notation "Pt" => Spectral.Pt q

lemma n_eq_r (q : ℕ) : n q=(DotLean003.r q:ℤ) := by unfold n DotLean003.r;push_cast;ring
lemma l_eq (q : ℕ) : l q=((q+1:ℕ):ℤ) := by unfold l;push_cast;ring
lemma k_eq (q : ℕ) : UnifiedOverlap.k q 1=(DotLean003.k q:ℤ) := by
  unfold UnifiedOverlap.k DotLean003.k
  rw [n_eq_r];push_cast;ring

lemma link_eq (B : Spectral.Family q) (x y : Pt) :
    link B x y=through B ({x,y}:Finset Pt) := by
  ext i;simp [link,through,insert_subset_iff]
lemma sig_eq (B : Spectral.Family q) (x y z : Pt) :
    sig B (link B x y) z=through B (insert z ({x,y}:Finset Pt)) := by
  ext i;simp [sig,link,through,insert_subset_iff,and_left_comm,and_comm]

lemma pair_card (x y : Pt) (hne : x≠y) : ({x,y}:Finset Pt).card=2 := by
  rw [card_insert_of_not_mem (by simp [hne]),card_singleton]

theorem point_base (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (DotLean003.v q) (DotLean003.k q) 4 (DotLean003.v q) B) :
    Base q 1 B := by
  refine ⟨by omega,by decide,?_,?_,?_,?_,?_,?_⟩
  · simp only [Spectral.Pt,Fintype.card_fin,k_eq,DotLean003.v,Nat.cast_mul]
  · intro i;rw [k_eq,h.uniform]
  · intro x y hxy;rw [link_eq,n_eq_r];exact_mod_cast h.pairMin x y hxy
  · intro x y z hxy hxz hyz
    rw [sig_eq,l_eq]
    have hcard : (insert z ({x,y}:Finset Pt)).card=3:=by
      rw [card_insert_of_not_mem (by simp [Ne.symm hxz,Ne.symm hyz]),pair_card x y hxy]
    exact_mod_cast DotLean003.triple_min (by omega : 3≤q) hc _ hcard
  · intro x y z w hxy hxz hxw hyz hyw hzw
    have hcard : ({x,y,z,w}:Finset Pt).card=4:=by
      rw [card_insert_of_not_mem (by simp [hxy,hxz,hxw]),card_insert_of_not_mem (by simp [hyz,hyw]),
        card_insert_of_not_mem (by simp [hzw]),card_singleton]
    obtain ⟨i,hi⟩:=hc.2 _ hcard
    exact ⟨i,hi (by simp),hi (by simp),hi (by simp),hi (by simp)⟩
  · intro i j hne;rw [n_eq_r]
    exact_mod_cast Spectral.block_intersection_le_two_r hq B h i j hne

lemma label_map (B : Spectral.Family q) (x y z : Pt) :
    (Signed.labelSignature B ({x,y}:Finset Pt) z).map
      (⟨Subtype.val,Subtype.val_injective⟩ : (↥(through B ({x,y}:Finset Pt))) ↪ Pt) =
       sig B (link B x y) z := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,hji⟩:=mem_map.mp hi
    change j.val=i at hji
    subst i
    have hjS : j.val∈link B x y:=by rw [link_eq];exact j.property
    have hjz : z∈B j.val:=by simpa [Signed.labelSignature] using hj
    exact mem_sig.mpr ⟨hjS,hjz⟩
  · intro hi
    obtain ⟨hiI,hiz⟩:=mem_sig.mp hi
    let j : ↥(through B ({x,y}:Finset Pt)) := ⟨i, by rw [←link_eq];exact hiI⟩
    exact mem_map.mpr ⟨j,by simp [Signed.labelSignature,j,hiz],rfl⟩

lemma sig_card_le_n (B : Spectral.Family q) {x y : Pt}
    (ht : (through B ({x,y}:Finset Pt)).card=DotLean003.r q) (z : Pt) :
    (through B (insert z ({x,y}:Finset Pt))).card≤DotLean003.r q := by
  rw [←ht,←link_eq,←sig_eq]
  exact card_le_card (sig_sub _ _ _)

lemma om_cast (B : Spectral.Family q) {x y : Pt}
    (ht : (through B ({x,y}:Finset Pt)).card=DotLean003.r q) (z : Pt) :
    om q B (link B x y) z=
      ((DotLean003.r q-(through B (insert z ({x,y}:Finset Pt))).card:ℕ):ℤ) := by
  unfold om
  rw [sig_eq,n_eq_r,Nat.cast_sub (sig_card_le_n B ht z)]

/-- The recovered plane is transported from subtype labels to original indices.
The selection is arbitrary (not Chosen). -/
theorem source_adapter (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (DotLean003.v q) (DotLean003.k q) 4 (DotLean003.v q) B)
    (x y : Pt) (hxy : x≠y)
    (hp : ({x,y}:Finset Pt)∈FinalAllocation.sources B)
    (sel : FinalAllocation.Selected B ({x,y}:Finset Pt)) :
    ∃ LL, Source q B x y (({x,y}:Finset Pt)∪sel.T) LL := by
  classical
  let p : Finset Pt:={x,y}
  let S : Finset Pt:=p∪sel.T
  let U:=link B x y
  have hpc: p.card=2:=pair_card x y hxy
  obtain ⟨_,ht,hd⟩:=FinalAllocation.sources_data B p hp
  have htZ : (U.card:ℤ)=n q:=by rw [n_eq_r,show U=through B p from link_eq B x y,ht]
  have hmin:=FinalAllocation.triple_signature_min hq B hc p hpc
  have hdZ : 0≤Signed.orderedLinkDeviation B p := by
    have hh:=Signed.ordered_link_deviation_real B p
    change 0<Spectral.d B (through B p) at hd
    exact_mod_cast (show (0:ℝ)≤(Signed.orderedLinkDeviation B p:ℝ) by linarith)
  obtain ⟨plane,hplane,_⟩:=Signed.actual_plane_recovery hq B h hc p hpc ht hdZ hmin
  let emb : (↥(through B p)) ↪ Pt:=⟨Subtype.val,Subtype.val_injective⟩
  let fL : Finset (↥(through B p))→Finset Pt := fun L=>L.map emb
  have hinj : Function.Injective fL := by
    intro L M H
    ext i
    constructor
    · intro hi
      have hmi : i.val∈fL L:=mem_map.mpr ⟨i,hi,rfl⟩
      rw [H] at hmi
      obtain ⟨j,hj,hji⟩:=mem_map.mp hmi
      exact (Subtype.val_injective hji) ▸ hj
    · intro hi
      have hmi : i.val∈fL M:=mem_map.mpr ⟨i,hi,rfl⟩
      rw [←H] at hmi
      obtain ⟨j,hj,hji⟩:=mem_map.mp hmi
      exact (Subtype.val_injective hji) ▸ hj
  let LL:=plane.lines.image fL
  have hTdis : Disjoint p sel.T := by
    rw [disjoint_left]
    intro z hz hT
    exact (mem_sdiff.mp (sel.outside hT)).2 hz
  have hScard : (S.card:ℤ)=l q := by
    have hcard : S.card=q+1:=by
      dsimp [S];rw [card_union_of_disjoint hTdis,hpc,sel.count];omega
    rw [hcard,l_eq]
  have hx : x∈S:=by simp [S,p]
  have hy : y∈S:=by simp [S,p]
  have hX : Xsum q B U S=(sel.X:ℤ) := by
    unfold Xsum
    rw [show S=p∪sel.T from rfl,sum_union hTdis]
    have hz0 : ∀ z∈p,om q B U z=0 := by
      intro z hz
      have hz' : z=x∨z=y:=by simpa [p] using hz
      rcases hz' with rfl|rfl
      · unfold U om;rw [sig_left,htZ];ring
      · unfold U om;rw [sig_right,htZ];ring
    rw [sum_eq_zero hz0,zero_add]
    simp_rw [show ∀ z,om q B U z=((DotLean003.r q-(through B (insert z p)).card:ℕ):ℤ) from
      fun z=>om_cast B ht z]
    rw [←Nat.cast_sum,sel.sum]
  have hxcap : sel.X≤3 := by
    by_cases h4:q=4
    · exact sel.cap4 h4
    by_cases h5:q=5
    · exact (sel.cap5 h5).trans (by decide)
    exact (sel.cap6 (by omega)).trans (by decide)
  let T:=tail q B U S
  have hTau : T.card≤q+1+sel.X := by
    have hsub : T⊆(univ\p)\sel.T := by
      intro z hz
      have hn: z∉S:=(mem_tail.mp hz).1
      simp [mem_sdiff,S] at hn ⊢;tauto
    have hpos : ∀ z∈T,1≤(through B (insert z p)).card-(q+1) := by
      intro z hz
      have H:=(mem_tail.mp hz).2
      unfold g U at H
      rw [sig_eq,l_eq] at H
      change 0<((through B (insert z p)).card:ℤ)-((q+1:ℕ):ℤ) at H
      omega
    have H1 : T.card≤∑ z∈T,((through B (insert z p)).card-(q+1)) := by
      calc
        _ = ∑ _z∈T,(1:ℕ) := by simp
        _ ≤ _ := sum_le_sum hpos
    exact H1.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun z _ _=>Nat.zero_le _)).trans_eq sel.tail)
  have hSmall : ((T.card:ℤ))+Xsum q B U S≤(q:ℤ)^2-2:=by
    have hh : (T.card:ℤ)≤(q:ℤ)+1+sel.X:=by exact_mod_cast hTau
    have hc : (sel.X:ℤ)≤3:=by exact_mod_cast hxcap
    have hqz:(4:ℤ)≤q:=by exact_mod_cast hq
    rw [hX]
    nlinarith [mul_nonneg (show (0:ℤ)≤(q:ℤ)-4 by omega) (show (0:ℤ)≤(q:ℤ)+3 by positivity)]
  have hcap : ∀ z∈S,om q B U z≤q:=by
    intro z hz
    have H:=single_le_sum (f:=om q B U) (fun t _=>om_nonneg htZ) hz
    change om q B U z≤Xsum q B U S at H
    rw [hX] at H
    have hC:(sel.X:ℤ)≤3:=by exact_mod_cast hxcap
    have hqz:(4:ℤ)≤q:=by exact_mod_cast hq
    omega
  have shortEq : shorts q B U=Strict.shortOccurrences (univ\p) (Signed.labelSignature B p) q := by
    ext z
    simp only [mem_shorts,Strict.shortOccurrences,mem_filter,mem_sdiff,mem_univ,true_and]
    have H : (sig B U z).card=(Signed.labelSignature B p z).card := by
      rw [←label_map B x y z,card_map]
    unfold g l
    rw [H]
    constructor
    · intro hg
      refine ⟨?_,by omega⟩
      intro hp'
      have hz' : z=x∨z=y:=by simpa [p] using hp'
      have hqz:(4:ℤ)≤q:=by exact_mod_cast hq
      rcases hz' with rfl|rfl
      · rw [←H,sig_left,htZ] at hg
        unfold n at hg;nlinarith
      · rw [←H,sig_right,htZ] at hg
        unfold n at hg;nlinarith
    · intro hg;omega
  have hLines : LL=(shorts q B U).image (sig B U) := by
    dsimp [LL];rw [hplane,←shortEq,image_image]
    apply image_congr
    intro z hz
    exact label_map B x y z
  have hMeet : ∀ L∈LL,∀ M∈LL,L≠M→(L∩M).card=1 := by
    intro L hL M hM hne
    obtain ⟨L',hL',rfl⟩:=mem_image.mp hL
    obtain ⟨M',hM',rfl⟩:=mem_image.mp hM
    have hh : L'≠M':=fun e=>hne (congrArg fL e)
    have he : fL L'∩fL M'=fL (L'∩M'):=by
      ext i
      constructor
      · rintro hi
        obtain ⟨p,hp,hpi⟩:=mem_map.mp (mem_inter.mp hi).1
        obtain ⟨t,ht,hti⟩:=mem_map.mp (mem_inter.mp hi).2
        have heq:p=t:=Subtype.val_injective (hpi.trans hti.symm)
        exact mem_map.mpr ⟨p,mem_inter.mpr ⟨hp,heq.symm ▸ ht⟩,hpi⟩
      · intro hi
        obtain ⟨p,hp,hpi⟩:=mem_map.mp hi
        exact mem_inter.mpr ⟨mem_map.mpr ⟨p,(mem_inter.mp hp).1,hpi⟩,
          mem_map.mpr ⟨p,(mem_inter.mp hp).2,hpi⟩⟩
    rw [he]
    change ((L'∩M').map emb).card=1
    rw [card_map]
    exact plane.meet L' hL' M' hM' hh
  have hDeg : ∀ i∈U,((LL.filter fun L=>i∈L).card:ℤ)=l q := by
    intro i hi
    let j : ↥(through B p):=⟨i,by rw [←link_eq];exact hi⟩
    have hE : LL.filter (fun L=>i∈L)=(plane.lines.filter (fun L=>j∈L)).image fL:=by
      ext L
      constructor
      · intro hL
        obtain ⟨hL,hiL⟩:=mem_filter.mp hL
        obtain ⟨L',hL',rfl⟩:=mem_image.mp hL
        obtain ⟨t,ht,hti⟩:=mem_map.mp hiL
        have htj:t=j:=Subtype.val_injective hti
        exact mem_image.mpr ⟨L',mem_filter.mpr ⟨hL',htj ▸ ht⟩,rfl⟩
      · intro hL
        obtain ⟨L',hL',rfl⟩:=mem_image.mp hL
        obtain ⟨hL',hj⟩:=mem_filter.mp hL'
        exact mem_filter.mpr ⟨mem_image.mpr ⟨L',hL',rfl⟩,mem_map.mpr ⟨j,hj,rfl⟩⟩
    rw [hE,card_image_of_injective _ hinj,plane.degree,l_eq]
  exact ⟨LL,⟨hxy,htZ,hx,hy,hScard,hSmall,hcap,hLines,hMeet,hDeg⟩⟩

/-- Point-deletion adapter for any selected positive omission. -/
theorem point_overlap_any (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (DotLean003.v q) (DotLean003.k q) 4 (DotLean003.v q) B)
    (x y w : Pt) (hxy : x≠y)
    (hp : ({x,y}:Finset Pt)∈FinalAllocation.sources B)
    (sel : FinalAllocation.Selected B ({x,y}:Finset Pt))
    (hw : w∈sel.T) (hpos: 0<DotLean003.r q-(through B (insert w ({x,y}:Finset Pt))).card) :
    DotLean003.r q<(through B ({x,w}:Finset Pt)).card ∧
    DotLean003.r q<(through B ({y,w}:Finset Pt)).card := by
  obtain ⟨LL,hs⟩:=source_adapter hq B h hc x y hxy hp sel
  obtain ⟨_,ht,_⟩:=FinalAllocation.sources_data B ({x,y}:Finset Pt) hp
  have H:=overlap (point_base hq B h hc) hs (mem_union_right _ hw)
    (show 0<om q B (link B x y) w by rw [om_cast B ht];exact_mod_cast hpos)
  rw [n_eq_r,link_eq,link_eq] at H
  exact ⟨by exact_mod_cast H.1,by exact_mod_cast H.2⟩

#print axioms point_base
#print axioms source_adapter
#print axioms point_overlap_any
end
end DotLean003.UnifiedOverlap.PointAdapter
