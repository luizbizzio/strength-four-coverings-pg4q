import DotLean001.LocalBucket
open Finset
namespace DotLean001
universe u v k
variable {α : Type u} {β : Type v} {κ : Type k} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

-- Sparse table built from the actual finite search domain; no externally supplied buckets.
def buildIndex (cs : Finset α) (key : α → κ) : Finset (κ × Finset α) :=
  (cs.image key).image (fun k => (k, cs.filter fun c => key c = k))

def lookupIndex (I : Finset (κ × Finset α)) (k : κ) : Finset α :=
  (I.filter fun p => p.1 = k).biUnion Prod.snd

theorem lookupIndex_iff (cs : Finset α) (key : α → κ) (k : κ) (c : α) :
    c ∈ lookupIndex (buildIndex cs key) k ↔ c ∈ cs ∧ key c = k := by
  constructor
  · intro h
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp h
    obtain ⟨hi,hk⟩ := mem_filter.mp hp
    obtain ⟨z,hz,he⟩ := mem_image.mp hi
    subst p
    simp at hk
    subst z
    exact mem_filter.mp hc
  · rintro ⟨hc,hk⟩
    refine mem_biUnion.mpr ⟨(k,cs.filter fun x => key x=k),?_,mem_filter.mpr ⟨hc,hk⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨k,mem_image.mpr ⟨c,hc,hk⟩,rfl⟩,rfl⟩

def directSearch (ps : Finset β) (cs : Finset α) (key : α→κ) (target : β→κ) :
    Finset (β×α) := (ps.product cs).filter (fun p => key p.2=target p.1)

def indexedSearch (ps : Finset β) (cs : Finset α) (key : α→κ) (target : β→κ) :
    Finset (β×α) :=
  let I := buildIndex cs key
  ps.biUnion fun p => (lookupIndex I (target p)).image (fun c => (p,c))

theorem indexedSearch_eq_direct (ps : Finset β) (cs : Finset α) (key : α→κ) (target : β→κ) :
    indexedSearch ps cs key target = directSearch ps cs key target := by
  ext z
  rcases z with ⟨p,c⟩
  constructor
  · intro h
    obtain ⟨p',hp',hc'⟩ := mem_biUnion.mp h
    obtain ⟨c',hc',he⟩ := mem_image.mp hc'
    have hpp : p'=p := congrArg Prod.fst he
    have hcc : c'=c := congrArg Prod.snd he
    subst p'
    subst c'
    obtain ⟨hc,hk⟩ := (lookupIndex_iff cs key (target p) c).mp hc'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp',hc⟩,hk⟩
  · intro h
    obtain ⟨hp,hk⟩ := mem_filter.mp h
    obtain ⟨hp,hc⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨c,(lookupIndex_iff cs key (target p) c).mpr ⟨hc,hk⟩,rfl⟩⟩

-- Residue-key matching is exactly simultaneous integrality on all lines.
theorem map_eq_iff_pointwise {δ : Type*} {ε : Type*} (l : List δ) (f g : δ→ε) :
    l.map f = l.map g ↔ ∀ x∈l, f x=g x := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem mod_diff_zero_iff (a b : ℤ) : (a-b)%3=0 ↔ a%3=b%3 := by omega

def residueKey (c : Nat) : List Int := planeLines.map (fun l => lineExcess l c % 3)
def requiredKey (pre : List Nat) : List Int :=
  planeLines.map (fun l => (34-(pre.map (lineExcess l)).sum)%3)

theorem residue_key_exact (pre : List Nat) (c : Nat) :
    residueKey c = requiredKey pre ↔
      ∀ l∈planeLines, (34-(pre.map (lineExcess l)).sum-lineExcess l c)%3=0 := by
  unfold residueKey requiredKey
  rw [map_eq_iff_pointwise]
  constructor
  · intro h l hl
    exact (mod_diff_zero_iff _ _).mpr (h l hl).symm
  · intro h l hl
    exact ((mod_diff_zero_iff _ _).mp (h l hl)).symm

#print axioms lookupIndex_iff
#print axioms indexedSearch_eq_direct
#print axioms residue_key_exact
end DotLean001
