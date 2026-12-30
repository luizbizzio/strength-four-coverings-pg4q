import DotLean001.ActualLineMatrixBounds
import DotLean001.ActualChargeMatrixRows
open Finset
open scoped BigOperators
namespace DotLean001

theorem AB_source_from_shape (B : Family 120) (h : IsCovering B)
    (a b' : Point) (hab : a≠b') (T : Finset Point) (htc : T.card=2)
    (htt : (through B T).card=13) (k : Nat)
    (hp : ({a,b'}:Finset Point)∈ABTargets B T k)
    (hpositive : ∀ w∉T,(linkSignature B T w).card=k →
      ∀ x∈T,13<(through B ({x,w}:Finset Point)).card) :
    ∃ y,ABChargeSource B a b' y k ∧
      ((T={a,y} ∧ (linkSignature B T b').card=k) ∨ (T={b',y} ∧ (linkSignature B T a).card=k)) := by
  obtain ⟨w,hw,hwk,x,hx,he⟩ := AB_target_shape B T {a,b'} k hp
  have hxw : x≠w := fun he=>hw (he ▸ hx)
  have hxP : x∈({a,b'}:Finset Point) := by rw [he]; simp
  have hwP : w∈({a,b'}:Finset Point) := by rw [he]; simp
  have hx' : x=a ∨ x=b' := by simpa using hxP
  have hw' : w=a ∨ w=b' := by simpa using hwP
  have hother : (T.erase x).card=1 := by rw [card_erase_of_mem hx,htc]
  obtain ⟨y,hy⟩ := card_eq_one.mp hother
  have hyT : y∈T := by
    have hh : y∈T.erase x := by rw [hy]; simp
    exact (mem_erase.mp hh).2
  have hyx : y≠x := by
    have hh : y∈T.erase x := by rw [hy]; simp
    exact (mem_erase.mp hh).1
  have hyw : y≠w := fun he=>hw (he ▸ hyT)
  have hT : T={x,y} := by
    rw [←insert_erase hx,hy]
  have hotherPos := hpositive w hw hwk y hyT
  rcases hx' with rfl|rfl
  · rcases hw' with rfl|rfl
    · contradiction
    · refine ⟨y,⟨hab,hyx,hyw,Or.inl ⟨?_,?_,?_⟩⟩,Or.inl ⟨hT,hwk⟩⟩
      · rwa [←hT]
      · have hswap : ({w,y}:Finset Point)=({y,w}:Finset Point) := by
          ext z
          simp [or_comm]
        rw [hswap]
        exact hotherPos
      · rwa [←hT]
  · rcases hw' with rfl|rfl
    · refine ⟨y,⟨hab,hyw,hyx,Or.inr ⟨?_,?_,?_⟩⟩,Or.inr ⟨hT,hwk⟩⟩
      · rwa [←hT]
      · have hswap : ({w,y}:Finset Point)=({y,w}:Finset Point) := by
          ext z
          simp [or_comm]
        rw [hswap]
        exact hotherPos
      · rwa [←hT]
    · contradiction

theorem AB_source_third_unique (B : Family b) (a b' y : Point) (k : Nat)
    (T R : Finset Point)
    (hT : (T={a,y} ∧ (through B ({a,y}:Finset Point)).card=13 ∧ 13<(through B ({b',y}:Finset Point)).card) ∨
          (T={b',y} ∧ (through B ({b',y}:Finset Point)).card=13 ∧ 13<(through B ({a,y}:Finset Point)).card))
    (hR : (R={a,y} ∧ (through B ({a,y}:Finset Point)).card=13 ∧ 13<(through B ({b',y}:Finset Point)).card) ∨
          (R={b',y} ∧ (through B ({b',y}:Finset Point)).card=13 ∧ 13<(through B ({a,y}:Finset Point)).card)) : T=R := by
  rcases hT with ⟨e1,h1,h2⟩|⟨e1,h1,h2⟩ <;>
    rcases hR with ⟨e2,h3,h4⟩|⟨e2,h3,h4⟩
  · exact e1.trans e2.symm
  · omega
  · omega
  · exact e1.trans e2.symm

-- A stronger shape retains the actual source orientation, not merely that
-- one of the two possible orientations is tight.
theorem AB_source_from_shape_strong (B : Family 120) (h : IsCovering B)
    (a b' : Point) (hab : a≠b') (T : Finset Point) (htc : T.card=2)
    (htt : (through B T).card=13) (k : Nat)
    (hp : ({a,b'}:Finset Point)∈ABTargets B T k)
    (hpositive : ∀ w∉T,(linkSignature B T w).card=k →
      ∀ x∈T,13<(through B ({x,w}:Finset Point)).card) :
    ∃ y,ABChargeSource B a b' y k ∧
      ((T={a,y} ∧ 13<(through B ({b',y}:Finset Point)).card ∧
        (linkSignature B T b').card=k) ∨
       (T={b',y} ∧ 13<(through B ({a,y}:Finset Point)).card ∧
        (linkSignature B T a).card=k)) := by
  obtain ⟨y,hsrc,hor⟩ := AB_source_from_shape B h a b' hab T htc htt k hp hpositive
  have hpos := hsrc.2.2.2
  refine ⟨y,hsrc,?_⟩
  rcases hor with ⟨he,hk⟩|⟨he,hk⟩
  · rw [he] at htt
    rcases hpos with hh|hh
    · exact Or.inl ⟨he,hh.2.1,hk⟩
    · omega
  · rw [he] at htt
    rcases hpos with hh|hh
    · omega
    · exact Or.inr ⟨he,hh.2.1,hk⟩

-- For any actual collection of source pairs, an exact orientation
-- witness gives an injection into third points and preserves source type.
theorem AB_matrix_source_group (B : Family 120) (a b' : Point) (k : Nat)
    (G : Finset (Finset Point)) (ht : ∀ T∈G,(through B T).card=13)
    (hshape : ∀ T∈G,∃ y,ABChargeSource B a b' y k ∧
      ((T={a,y} ∧ 13<(through B ({b',y}:Finset Point)).card ∧ (linkSignature B T b').card=k) ∨
       (T={b',y} ∧ 13<(through B ({a,y}:Finset Point)).card ∧ (linkSignature B T a).card=k))) :
    ∃ A : Finset Point,A.card=G.card ∧
      (∀ y∈A,ABChargeSource B a b' y k) ∧
      (∀ y∈A,∃ T∈G,
        ((T={a,y} ∧ (linkSignature B T b').card=k) ∨
         (T={b',y} ∧ (linkSignature B T a).card=k))) := by
  classical
  let f : ↥G→ Point := fun T=>Classical.choose (hshape T.val T.property)
  have hf (T : ↥G) :
      ABChargeSource B a b' (f T) k ∧
        ((T.val={a,f T} ∧ 13<(through B ({b',f T}:Finset Point)).card ∧ (linkSignature B T.val b').card=k) ∨
         (T.val={b',f T} ∧ 13<(through B ({a,f T}:Finset Point)).card ∧ (linkSignature B T.val a).card=k)) :=
    Classical.choose_spec (hshape T.val T.property)
  have hinj : Function.Injective f := by
    intro T R he
    apply Subtype.ext
    obtain ⟨_,hT⟩ := hf T
    obtain ⟨_,hR⟩ := hf R
    rw [←he] at hR
    have hTT := ht T.val T.property
    have hRR := ht R.val R.property
    rcases hT with ⟨e1,h1,_⟩|⟨e1,h1,_⟩ <;>
      rcases hR with ⟨e2,h2,_⟩|⟨e2,h2,_⟩
    · exact e1.trans e2.symm
    · rw [e1] at hTT
      omega
    · rw [e1] at hTT
      omega
    · exact e1.trans e2.symm
  let A := G.attach.image f
  refine ⟨A,by rw [card_image_of_injective _ hinj,card_attach],?_ ,?_⟩
  · intro y hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
    exact (hf T).1
  · intro y hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
    refine ⟨T.val,T.property,?_⟩
    rcases (hf T).2 with ⟨he,_,hk⟩|⟨he,_,hk⟩
    · exact Or.inl ⟨he,hk⟩
    · exact Or.inr ⟨he,hk⟩

#print axioms AB_source_from_shape_strong
#print axioms AB_matrix_source_group
end DotLean001
