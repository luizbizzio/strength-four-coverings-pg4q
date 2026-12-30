import DotLean003.FinalPointCores
import DotLean003.UnitRetained

namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
set_option maxHeartbeats 3000000
variable {q : ℕ}

def receivesTransfer (B : Spectral.Family q) (p : Finset (Spectral.Pt q))
    (R : Route B p) (u : Finset (Spectral.Pt q)) : Prop :=
  match R with
  | .core _ => False
  | .cross _ _ _ _ _ _ _ => False
  | .transfer s x y _ _ _ _ _ => u={x,s.w} ∨ u={y,s.w}

def transferSources (B : Spectral.Family q) (R : Plan B) (u : Finset (Spectral.Pt q)) :
    Finset ↥(sources B) := by
  classical
  exact (sources B).attach.filter (fun p=>receivesTransfer B p.val (R p) u)

def transferPortion (B : Spectral.Family q) (R : Plan B) (u : Finset (Spectral.Pt q)) : ℝ :=
  ∑ p ∈ transferSources B R u,(localDeviation B p.val/2)

/-- Record the recipient-oriented identity, independent of which original
source endpoint was listed first by the routing plan. -/
structure TransferInfo (B : Spectral.Family q) (p u : Finset (Spectral.Pt q)) where
  s : Chosen B p
  a : Spectral.Pt q
  y : Spectral.Pt q
  distinct : a ≠ y
  sourceEq : p={a,y}
  recipientEq : u={a,s.w}
  otherPositive : r q < (through B ({y,s.w}:Finset (Spectral.Pt q))).card

theorem transfer_info_exists (B : Spectral.Family q) (p u : Finset (Spectral.Pt q))
    (R : Route B p) (h : receivesTransfer B p R u) : Nonempty (TransferInfo B p u) := by
  cases R with
  | core hc => exact False.elim h
  | cross s x y hxy hp hnc ht => exact False.elim h
  | transfer s x y hxy hp hnc hx hy =>
    change u={x,s.w} ∨ u={y,s.w} at h
    rcases h with h|h
    · exact ⟨⟨s,x,y,hxy,hp,h,hy⟩⟩
    · exact ⟨⟨s,y,x,hxy.symm,by rw [hp,pair_comm],h,hx⟩⟩

def transferInfo (B : Spectral.Family q) (R : Plan B) (u : Finset (Spectral.Pt q))
    (p : ↥(transferSources B R u)) : TransferInfo B p.val.val u := by
  classical
  have hp := p.property
  unfold transferSources at hp
  exact Classical.choice (transfer_info_exists B p.val.val u (R p.val) (by simpa only [mem_filter,mem_attach,true_and] using hp))

theorem info_selected_outside (B : Spectral.Family q) (p u : Finset (Spectral.Pt q))
    (t : TransferInfo B p u) : t.s.w ∉ p := (mem_sdiff.mp (t.s.outside t.s.selected)).2

theorem info_recipient_distinct (B : Spectral.Family q) (p u : Finset (Spectral.Pt q))
    (t : TransferInfo B p u) : t.a ≠ t.s.w := by
  intro he
  have ha : t.a ∈ p := (congrArg (fun P => t.a ∈ P) t.sourceEq).mpr (by simp)
  exact info_selected_outside B p u t (he ▸ ha)

theorem info_witness_outside (B : Spectral.Family q) (p u : Finset (Spectral.Pt q))
    (t : TransferInfo B p u) : t.y ∉ u := by
  intro hy
  have hy' : t.y ∈ ({t.a,t.s.w}:Finset (Spectral.Pt q)) :=
    (congrArg (fun U => t.y ∈ U) t.recipientEq).mp hy
  simp only [mem_insert,mem_singleton] at hy'
  rcases hy' with h|h
  · exact t.distinct h.symm
  · have hyP : t.y ∈ p := (congrArg (fun P => t.y ∈ P) t.sourceEq).mpr (by simp)
    exact info_selected_outside B p u t (h ▸ hyP)

theorem info_triple_eq (B : Spectral.Family q) (p u : Finset (Spectral.Pt q))
    (t : TransferInfo B p u) :
    insert t.y u=insert t.s.w p := by
  calc
    insert t.y u = insert t.y {t.a,t.s.w} := congrArg (insert t.y) t.recipientEq
    _ = insert t.s.w {t.a,t.y} := by
      ext z
      simp only [mem_insert,mem_singleton]
      tauto
    _ = insert t.s.w p := congrArg (insert t.s.w) t.sourceEq.symm

theorem info_triple_card (B : Spectral.Family q) (p u : Finset (Spectral.Pt q))
    (t : TransferInfo B p u) (hp : p ∈ sources B) :
    (through B (insert t.y u)).card+t.s.h=r q := by
  have ht := (sources_data B p hp).2.1
  have hle := card_le_card (through_mono B (subset_insert t.s.w p))
  rw [ht] at hle
  rw [info_triple_eq B p u t]
  have hh := t.s.omission
  omega

/-- The third point uniquely determines its incoming transfer source.
If the common endpoint were swapped, the original other recipient would
become a forbidden tight source. -/
theorem incoming_witness_injective (B : Spectral.Family q) (R : Plan B)
    (u : Finset (Spectral.Pt q)) :
    Function.Injective (fun p : ↥(transferSources B R u)=>(transferInfo B R u p).y) := by
  intro p p' he
  let t := transferInfo B R u p
  let t' := transferInfo B R u p'
  change t.y=t'.y at he
  have hu := t.recipientEq.symm.trans t'.recipientEq
  have ha' : t'.a ∈ ({t.a,t.s.w}:Finset (Spectral.Pt q)) := by rw [hu]; simp
  simp only [mem_insert,mem_singleton] at ha'
  rcases ha' with ha'|ha'
  · apply Subtype.ext
    apply Subtype.ext
    have ht' := t'.sourceEq
    rw [ha',←he] at ht'
    exact t.sourceEq.trans ht'.symm
  · have hsame : p'.val.val={t.y,t.s.w} := by
      rw [t'.sourceEq,ha',←he,pair_comm]
    have htight := (sources_data B p'.val.val p'.val.property).2.1
    rw [hsame] at htight
    exact False.elim (by have hh := t.otherPositive; omega)

def incomingWitnesses (B : Spectral.Family q) (R : Plan B) (u : Finset (Spectral.Pt q)) :
    Finset (Spectral.Pt q) :=
  (transferSources B R u).attach.image (fun p=>(transferInfo B R u p).y)

theorem witness_count_exact (B : Spectral.Family q) (R : Plan B) (u : Finset (Spectral.Pt q)) :
    (incomingWitnesses B R u).card=(transferSources B R u).card := by
  unfold incomingWitnesses
  rw [card_image_of_injective _ (incoming_witness_injective B R u),card_attach]

theorem witness_data (hq : 4 ≤ q) (B : Spectral.Family q) (R : Plan B)
    (u : Finset (Spectral.Pt q)) (z : Spectral.Pt q)
    (hz : z ∈ incomingWitnesses B R u) :
    z ∉ u ∧ r q ≤ (through B (insert z u)).card+3 := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hz
  let t := transferInfo B R u p
  have hpar := selected_params hq B p.val.val t.s
  have htr := info_triple_card B p.val.val u t p.val.property
  refine ⟨info_witness_outside B p.val.val u t,?_⟩
  change r q ≤ (through B (insert t.y u)).card+3
  have hh : t.s.h ≤ 3 := hpar.1.trans hpar.2.1
  omega

theorem info_h_caps (hq : 4 ≤ q) (B : Spectral.Family q) (p u : Finset (Spectral.Pt q))
    (t : TransferInfo B p u) :
    (q=4 → t.s.h ≤ 3) ∧ (q=5 → t.s.h ≤ 2) ∧ (6 ≤ q → t.s.h ≤ 1) := by
  have hpar := selected_params hq B p t.s
  exact ⟨fun h=>hpar.1.trans (t.s.cap4 h),
    fun h=>hpar.1.trans (t.s.cap5 h),fun h=>hpar.1.trans (t.s.cap6 h)⟩

/-- Actual source routing separates the core-independent and genuine
noncore parts, with no mass double-counting. -/
theorem point_incoming_split (B : Spectral.Family q) (R : Plan B)
    (u : Finset (Spectral.Pt q)) :
    pointIncoming B R u=corePortion B u+transferPortion B R u := by
  classical
  have ht (p : ↥(sources B)) :
      pointOut B p.val (R p) u =
      (if ((Allocation.commonPoints B (through B p.val)).card=q+1 ∧
        u ∈ Allocation.positivePairs B (through B p.val) (r q)) then
          localDeviation B p.val/((Allocation.positivePairs B (through B p.val) (r q)).card:ℝ)
        else 0) +
      (if receivesTransfer B p.val (R p) u then localDeviation B p.val/2 else 0) := by
    cases R p with
    | core hc => simp [pointOut,receivesTransfer,hc]
    | transfer s x y hxy hp hnc hx hy => simp [pointOut,receivesTransfer,hnc]
    | cross s x y hxy hp hnc htx => simp [pointOut,receivesTransfer,hnc]
  let c (p : Finset (Spectral.Pt q)) : ℝ :=
    if ((Allocation.commonPoints B (through B p)).card=q+1 ∧
      u ∈ Allocation.positivePairs B (through B p) (r q)) then
        localDeviation B p/((Allocation.positivePairs B (through B p) (r q)).card:ℝ)
      else 0
  have hc : (∑ p ∈ (sources B).attach,c p.val)=corePortion B u := by
    rw [sum_attach]
    unfold corePortion coreSources c
    rw [sum_filter]
  have htrans : (∑ p ∈ (sources B).attach,
    (if receivesTransfer B p.val (R p) u then localDeviation B p.val/2 else 0)) =
      transferPortion B R u := by
    unfold transferPortion transferSources
    rw [sum_filter]
  unfold pointIncoming
  simp_rw [ht,sum_add_distrib]
  change (∑ p ∈ (sources B).attach,c p.val) + _ = _
  rw [hc,htrans]

/-- The noncore witness sum is strictly below the normalized point budget
for every positive excess, using actual triple counts and orientation
uniqueness. -/
theorem actual_transfer_bound (hq : 4 ≤ q) (B : Spectral.Family q)
    (cover : Covers (v q) (k q) 4 (v q) B) (R : Plan B)
    (u : Finset (Spectral.Pt q)) (hu : u ∈ positive B) :
    transferPortion B R u < (r q:ℝ)^2/2*(3*((pairExcess B u:ℝ)+1)/13) := by
  let W := incomingWitnesses B R u
  let T := transferSources B R u
  let g (z : Spectral.Pt q) := ((through B (insert z u)).card:ℝ)-((q:ℝ)+1)
  let f := (pairExcess B u:ℝ)
  let c := 3*Allocation.ell (q:ℝ)/2
  have huc : u.card=2 := (mem_powersetCard.mp (mem_filter.mp hu).1).2
  have hWU : W ⊆ univ\u := fun z hz=>mem_sdiff.mpr ⟨mem_univ _,(witness_data hq B R u z hz).1⟩
  have hg0 (z : Spectral.Pt q) (hz : z ∈ univ\u) : 0 ≤ g z := by
    have hm := triple_signature_min hq B cover u huc z hz
    have hR : (q:ℝ)+1 ≤ ((through B (insert z u)).card:ℝ) := by exact_mod_cast hm
    exact sub_nonneg.mpr hR
  have hg (z : Spectral.Pt q) (hz : z ∈ W) : (q:ℝ)^2-3 ≤ g z := by
    have ht := (witness_data hq B R u z hz).2
    have hR : (r q:ℝ) ≤ ((through B (insert z u)).card:ℝ)+3 := by exact_mod_cast ht
    unfold r at hR
    push_cast at hR
    dsimp [g]
    linarith only [hR]
  have htotal : (∑ z ∈ univ\u,g z)=Allocation.tail q+(Allocation.block q-2)*f := by
    have ht := triple_excess_sum_general_Z hq B cover u huc
    have hcast := congrArg (fun z:ℤ=>(z:ℝ)) ht
    push_cast at hcast
    have hmin : r q ≤ (through B u).card := le_of_lt (mem_filter.mp hu).2
    dsimp [g,f,pairExcess]
    rw [Nat.cast_sub hmin]
    have hk : (k q:ℝ)=Allocation.block q := by
      unfold k r Allocation.block Allocation.rad
      push_cast <;> ring
    rw [←hk]
    simpa [Signed.linkSignature,Allocation.tail,Allocation.ell] using hcast
  have hStrict := Allocation.noncore_incoming_charge_bound (q:ℝ) f (by exact_mod_cast hq)
    (by positivity) (univ\u) W g (fun _=>c) hWU hg0 hg htotal (fun _ _=>le_rfl)
  have hEach (p : ↥(sources B)) (hp : p ∈ T) : localDeviation B p.val/2 ≤ c := by
    let t := transferInfo B R u ⟨p,hp⟩
    have hcap := source_dev_cap hq B p.val t.s
    obtain ⟨h4,h5,h6⟩ := info_h_caps hq B p.val u t
    have hmono := Compression.sourceCap_monotone_valid hq (show 0 < (1:ℕ) by omega)
      (by have := t.s.positive; omega) h4 h5 h6
    have hmono' : Compression.sourceCap q t.s.h ≤ 3*Allocation.ell (q:ℝ) := by
      simpa [Compression.sourceCap,Allocation.ell] using hmono
    dsimp [c]
    exact div_le_div_of_nonneg_right (hcap.trans hmono') (by norm_num)
  have hBound : transferPortion B R u ≤ (W.card:ℝ)*c := by
    change ∑ p ∈ T,(localDeviation B p.val/2) ≤ _
    calc
      _ ≤ ∑ _p ∈ T,c := sum_le_sum hEach
      _ = _ := by simp [nsmul_eq_mul,W,T,witness_count_exact]
  have hR : (r q:ℝ)=Allocation.rad q := by simp [r,Allocation.rad]
  rw [hR]
  exact hBound.trans_lt (by simpa [nsmul_eq_mul,W,c,f] using hStrict)

/-- A core and a noncore incoming transfer cannot coexist at excess ≤ 2;
this applies to the actual recipient's selected routes. -/
theorem no_transfer_with_core (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (R : Plan B) (u : Finset (Spectral.Pt q)) (hu : u ∈ positive B)
    (hf : pairExcess B u ≤ 2) (hcore : (incomingCores B u).Nonempty) :
    transferSources B R u=∅ := by
  by_contra hne
  have htne : (transferSources B R u).Nonempty := nonempty_iff_ne_empty.mpr hne
  obtain ⟨p,hp⟩ := htne
  obtain ⟨C,hC⟩ := hcore
  let t := transferInfo B R u ⟨p,hp⟩
  obtain ⟨_,_,_,hCard,_,hpos,_⟩ := incoming_core_data B u C hC
  obtain ⟨_,_,_,hout⟩ := incoming_core_geometry hq B hB cover u C hC
  have hab : ({t.a,t.s.w}:Finset (Spectral.Pt q)) ⊆ Allocation.commonPoints B C := by
    rw [←t.recipientEq]
    exact (mem_powersetCard.mp (mem_filter.mp hpos).1).1
  have hrecipient : (through B u).card=r q+pairExcess B u := by
    unfold pairExcess
    have hh := (mem_filter.mp hu).2
    omega
  have hsource := (sources_data B p.val p.property).2.1
  have htr := info_triple_card B p.val u t p.property
  have hparam := selected_params hq B p.val t.s
  apply Allocation.no_core_and_transfer_small_f B C t.a t.s.w t.y q
    (pairExcess B u) t.s.h hq hf t.s.positive (hparam.1.trans hparam.2.1)
  · exact hCard
  · exact hab
  · change (through B {t.a,t.s.w}).card=r q+pairExcess B u
    simpa only [←t.recipientEq] using hrecipient
  · change (through B {t.a,t.y}).card=r q
    simpa only [←t.sourceEq] using hsource
  · change (through B {t.a,t.s.w,t.y}).card+t.s.h=r q
    have hEq : ({t.a,t.s.w,t.y}:Finset (Spectral.Pt q))=insert t.y u := by
      calc
        ({t.a,t.s.w,t.y}:Finset (Spectral.Pt q)) = insert t.y {t.a,t.s.w} := by
          ext z
          simp only [mem_insert,mem_singleton]
          tauto
        _ = insert t.y u := congrArg (insert t.y) t.recipientEq.symm
    rwa [hEq]
  · exact hout

end
end DotLean003.FinalAllocation
