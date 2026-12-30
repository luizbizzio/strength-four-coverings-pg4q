import DotLean001.TypedSearch
import DotLean001.LookupFilter
open Finset
namespace DotLean001
-- The 13 keys of the last-position search, constructed by the plane itself.
def starKey (p : Fin 13) : List Int :=
  orderedPlane.map (fun L => if p ∈ L then 1 else 0)
def linePlusPoint : Finset Sig :=
  planeSet.biUnion (fun L => ((univ : Finset (Fin 13)) \ L).image fun p => insert p L)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem star_key_for_line_plus : ∀ L ∈ planeSet, ∀ p : Fin 13, p ∉ L →
  typedKey (insert p L) = starKey p := by
  intro L hl
  have hmem : L ∈ orderedPlane := by simpa [planeSet] using hl
  have hlist : orderedPlane.all (fun K => decide (∀ p : Fin 13, p ∉ K →
      typedKey (insert p K) = starKey p)) = true := by decide
  have h : ∀ K ∈ orderedPlane, ∀ p : Fin 13, p ∉ K → typedKey (insert p K)=starKey p := by
    simpa [List.all_eq_true] using hlist
  exact h L hmem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem star_keys_distinct : Function.Injective starKey := by
  have h : ∀ p q : Fin 13, starKey p = starKey q → p=q := by decide
  intro p q hpq
  exact h p q hpq

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem last_line_count : linePlusPoint.card = 117 := by decide

def linesNotThrough (p : Fin 13) : Finset Sig := planeSet.filter (fun L => p ∉ L)
theorem nine_lines_not_through : ∀ p : Fin 13, (linesNotThrough p).card = 9 := by decide


#print axioms star_key_for_line_plus
#print axioms star_keys_distinct
#print axioms last_line_count
#print axioms nine_lines_not_through
end DotLean001
