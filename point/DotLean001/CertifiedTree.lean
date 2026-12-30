import DotLean001.CodeList
namespace DotLean001

inductive KeyTree where
  | leaf
  | node (key count : Nat) (left right : KeyTree)
deriving Repr

def KeyTree.entries : KeyTree → List (Nat×Nat)
  | .leaf => []
  | .node k c l r => l.entries ++ [(k,c)] ++ r.entries
def KeyTree.expand : KeyTree → List Nat
  | .leaf => []
  | .node k c l r => l.expand ++ List.replicate c k ++ r.expand
def KeyTree.find : KeyTree → Nat → Nat
  | .leaf,_ => 0
  | .node k c l r,x => if x<k then l.find x else if k<x then r.find x else c

-- Ordering certificate is generated from the tree itself, not an external assertion.
def KeyTree.ordered : KeyTree → Prop
  | .leaf => True
  | .node k _ l r =>
    l.ordered ∧ r.ordered ∧ (∀ x∈l.expand,x<k) ∧ (∀ x∈r.expand,k<x)
def KeyTree.decOrdered : (t : KeyTree) → Decidable t.ordered
  | .leaf => isTrue trivial
  | .node k c l r => by
      letI : Decidable l.ordered := KeyTree.decOrdered l
      letI : Decidable r.ordered := KeyTree.decOrdered r
      unfold KeyTree.ordered
      infer_instance
instance (t : KeyTree) : Decidable t.ordered := t.decOrdered

theorem no_count_of_bound (s : List Nat) (k : Nat) (h : ∀ x∈s, x≠k) :
    s.count k=0 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp [hx,Ne.symm hx,hs]

theorem KeyTree.find_exact (t : KeyTree) (ht : t.ordered) (x : Nat) :
    t.find x=t.expand.count x := by
  induction t with
  | leaf => rfl
  | node k c l r il ir =>
    obtain ⟨hl,hr,hL,hR⟩ := ht
    simp only [KeyTree.find,KeyTree.expand,List.count_append,List.count_replicate]
    by_cases hx : x<k
    · have hne : x≠k := ne_of_lt hx
      have hr0 : r.expand.count x=0 :=
        no_count_of_bound _ _ (fun y hy => by have := hR y hy; omega)
      simp [hx,hne,Ne.symm hne,hr0,il hl]
    · by_cases hk : k<x
      · have hne : x≠k := ne_of_gt hk
        have hl0 : l.expand.count x=0 :=
          no_count_of_bound _ _ (fun y hy => by have := hL y hy; omega)
        simp [hx,hk,hne,Ne.symm hne,hl0,ir hr]
      · have he : x=k := by omega
        subst x
        have hl0 : l.expand.count k=0 :=
          no_count_of_bound _ _ (fun y hy => ne_of_lt (hL y hy))
        have hr0 : r.expand.count k=0 :=
          no_count_of_bound _ _ (fun y hy => ne_of_gt (hR y hy))
        simp [hl0,hr0]

theorem KeyTree.find_multiset_exact (t : KeyTree) (ht : t.ordered) (cs : Multiset Nat)
    (hc : (t.expand : Multiset Nat)=cs) (x : Nat) :
    t.find x=cs.count x := by
  rw [KeyTree.find_exact t ht x,←hc]
  simp

#print axioms KeyTree.find_exact
#print axioms KeyTree.find_multiset_exact
end DotLean001
