import DotLean001.StarWeighted
import DotLean001.CodeList
import DotLean001.TernaryDecode
open Finset
open scoped BigOperators
namespace DotLean001

def complementKey : List Int → List Int → List Int → List Int
 | a::as,b::bs,c::cs => (34-a-b-c)%3 :: complementKey as bs cs
 | _,_,_ => []

theorem complement_key_map (ls : List Sig) (A B : Sig) (p : Fin 13) :
   complementKey (ls.map (fun L => typedExcess L A % 3))
     (ls.map (fun L => typedExcess L B % 3))
     (ls.map (fun L => if p∈L then 1 else 0)) =
   ls.map (fun L => (34-typedExcess L A-typedExcess L B-(if p∈L then 1 else 0))%3) := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    simp only [List.map_cons,complementKey,ih]
    congr 1
    omega

theorem star_target_from_keys (A B : Sig) (p : Fin 13) :
    starTarget A B p = complementKey (typedKey A) (typedKey B) (starKey p) :=
  (complement_key_map orderedPlane A B p).symm

def codedTarget (ka kb : Nat) (p : Fin 13) : Nat :=
    ternaryCode (complementKey (decodeTernary 13 ka) (decodeTernary 13 kb) (starKey p))

theorem coded_star_target (A B : Sig) (p : Fin 13) :
    codedTarget (ternaryCode (typedKey A)) (ternaryCode (typedKey B)) p =
      ternaryCode (starTarget A B p) := by
  have ha : (typedKey A).length=13 := by simp [typedKey,orderedPlane]
  have hb : (typedKey B).length=13 := by simp [typedKey,orderedPlane]
  have hda : decodeTernary 13 (ternaryCode (typedKey A))=typedKey A := by rw [←ha,decode_code _ (typedKey_digits A)]
  have hdb : decodeTernary 13 (ternaryCode (typedKey B))=typedKey B := by rw [←hb,decode_code _ (typedKey_digits B)]
  unfold codedTarget
  rw [hda,hdb,←star_target_from_keys]

def numericCount (as bs cs : Multiset Nat) : Nat :=
  (as.map (fun ka => (bs.map (fun kb => ∑ p : Fin 13, 9*cs.count (codedTarget ka kb p))).sum)).sum

theorem starTarget_length (A B : Sig) (p : Fin 13) : (starTarget A B p).length=orderedPlane.length := by
  simp [starTarget]
theorem starTarget_digits (A B : Sig) (p : Fin 13) : ∀ x∈starTarget A B p, 0≤x ∧ x<3 := by
  intro x hx
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hx
  omega

theorem coded_count_exact (a b c : Nat) :
   (typedIndexed a b c 1).card = numericCount (codeList a) (codeList b) (codeList c) := by
  rw [reverse_index_count]
  unfold numericCount codeList
  simp only [Multiset.map_map,Function.comp_apply]
  change (∑ A ∈ typedChoices a, ∑ B ∈ typedChoices b, ∑ p : Fin 13,
    9*(lookupIndex (buildIndex (typedChoices c) typedKey) (starTarget A B p)).card) =
    ∑ A ∈ typedChoices a, ∑ B ∈ typedChoices b, ∑ p : Fin 13,
      9*((typedChoices c).val.map (ternaryCode ∘ typedKey)).count
        (codedTarget (ternaryCode (typedKey A)) (ternaryCode (typedKey B)) p)
  apply sum_congr rfl
  intro A ha
  apply sum_congr rfl
  intro B hb
  apply sum_congr rfl
  intro p hp
  rw [code_lookup_count c _ (starTarget_length A B p) (starTarget_digits A B p),
    coded_star_target]
  rfl

#print axioms coded_count_exact
end DotLean001
