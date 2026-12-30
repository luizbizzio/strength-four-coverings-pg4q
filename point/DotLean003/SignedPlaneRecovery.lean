import DotLean003.SignedConcentrationActual
import DotLean003.StrictMatchingConcentrationBridge

open Finset
open scoped BigOperators
namespace DotLean003.Signed
open DotLean002
variable {q : ℕ}

/-- A signature in the actual label type of the link, rather than the
ambient square block index set. -/
def labelSignature (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (z : Spectral.Pt q) : Finset (↥(through B S)) :=
  univ.filter (fun i => z∈B i.val)

theorem labelSignature_card (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (z : Spectral.Pt q) : (labelSignature B S z).card=(linkSignature B S z).card := by
  let emb : (↥(through B S)) ↪ Spectral.Pt q := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (labelSignature B S z).map emb=linkSignature B S z := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,hji⟩ := mem_map.mp hi
      change j.val=i at hji
      subst i
      have hjS : S⊆B j.val := (mem_filter.mp j.property).2
      have hjz : z∈B j.val := by simpa [labelSignature] using hj
      exact mem_filter.mpr ⟨mem_univ _,insert_subset_iff.mpr ⟨hjz,hjS⟩⟩
    · intro hi
      have hmem : insert z S⊆B i := by simpa [linkSignature,through] using hi
      have hiS : i∈through B S := by
        simp [through,(insert_subset_iff.mp hmem).2]
      let j : ↥(through B S) := ⟨i,hiS⟩
      refine mem_map.mpr ⟨j,?_,rfl⟩
      simp [labelSignature,j,(insert_subset_iff.mp hmem).1]
  rw [←he,card_map]

theorem labelSignature_degree (B : Spectral.Family q) (h : Spectral.Regular q B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (i : ↥(through B S)) :
    Strict.occDegree (univ\S) (labelSignature B S) i=k q-2 := by
  have hiS : S⊆B i.val := (mem_filter.mp i.property).2
  unfold Strict.occDegree
  have hf : ((univ\S).filter (fun z=>i∈labelSignature B S z))=B i.val\S := by
    ext z
    simp [labelSignature,and_comm]
  rw [hf,card_sdiff hiS,h.uniform,hs]

theorem labelSignature_intersect (B : Spectral.Family q)
    (h : Covers (v q) (k q) 4 (v q) B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (z : Spectral.Pt q) (hz : z∈univ\S)
    (w : Spectral.Pt q) (hw : w∈univ\S) (hne : z≠w) :
    (labelSignature B S z∩labelSignature B S w).Nonempty := by
  have hzn := (mem_sdiff.mp hz).2
  have hwn := (mem_sdiff.mp hw).2
  have hzn' : z∉insert w S := by simp [hne,hzn]
  have hcard : (insert z (insert w S)).card=4 := by
    rw [card_insert_of_not_mem hzn',card_insert_of_not_mem hwn,hs]
  obtain ⟨i,hi⟩ := h.2 (insert z (insert w S)) hcard
  have hinc := insert_subset_iff.mp hi
  have hinc2 := insert_subset_iff.mp hinc.2
  have hiS : i∈through B S := by simp [through,hinc2.2]
  let j : ↥(through B S) := ⟨i,hiS⟩
  exact ⟨j,by simp [labelSignature,j,hinc.1,hinc2.1]⟩

/-- Plane recovery in the actual label type. The sole input conditions
beyond cardinality and nonnegative signed deviation are the regularity
and triple-minimum consequences of an actual covering. -/
theorem actual_plane_recovery (hq : 4≤q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hd : 0≤orderedLinkDeviation B S)
    (hmin : ∀ z∈univ\S,q+1≤(linkSignature B S z).card) :
    ∃ plane : DotLean002.Plane q (↥(through B S)),
      plane.lines=(Strict.shortOccurrences (univ\S) (labelSignature B S) q).image (labelSignature B S) ∧
      ∀ z∈univ\S, ∀ L∈plane.lines,(labelSignature B S z∩L).Nonempty := by
  obtain ⟨T,X,hTO,hTcard,hX,htail,h4,h5,h6,_⟩ :=
    actual_concentrated_selection hq B h S hs ht hd hmin
  have hlabels : Fintype.card (↥(through B S))=q^2+q+1 := by
    rw [Fintype.card_coe,ht]
    rfl
  have hK : k q=q*(q^2+q+1)+1 := rfl
  have hOcard : (univ\S).card=q*k q-2 := by
    simp [card_sdiff (subset_univ S),hs,v]
  have hmins : ∀ z∈univ\S,q+1≤(labelSignature B S z).card := by
    intro z hz
    rw [labelSignature_card]
    exact hmin z hz
  have hXle : (∑ z∈T,(Fintype.card (↥(through B S))-(labelSignature B S z).card))≤X := by
    simpa only [labelSignature_card,Fintype.card_coe,ht,hX] using Nat.le_refl X
  have htLe : (∑ z∈(univ\S)\T,((labelSignature B S z).card-(q+1)))≤q+1+X := by
    simpa only [labelSignature_card,htail] using Nat.le_refl (q+1+X)
  exact Strict.concentrated_signatures_recover_plane q (k q) X hq (univ\S) T (labelSignature B S)
    hlabels hK hOcard hTO hTcard hmins (labelSignature_degree B h S hs)
    htLe hXle h4 h5 h6 (labelSignature_intersect B hc S hs)

#print axioms actual_plane_recovery
end DotLean003.Signed
