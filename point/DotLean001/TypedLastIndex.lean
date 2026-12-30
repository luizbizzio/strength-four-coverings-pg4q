import DotLean001.StarFacts
open Finset
namespace DotLean001

-- All possible last choices, including completeness, are checked by kernel reduction
-- against the full powersetCard domain, not supplied masks.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem last_choices_line_plus : typedChoices 1 = linePlusPoint := by decide

theorem last_key_range (S : Sig) (hs : S ∈ typedChoices 1) :
    ∃ p : Fin 13, typedKey S = starKey p := by
  rw [last_choices_line_plus] at hs
  obtain ⟨L,hL,hm⟩ := mem_biUnion.mp hs
  obtain ⟨p,hp,he⟩ := mem_image.mp hm
  rw [← he]
  exact ⟨p, star_key_for_line_plus L hL p (mem_sdiff.mp hp).2⟩

theorem star_bucket_eq (p : Fin 13) :
    lookupIndex (buildIndex (typedChoices 1) typedKey) (starKey p) =
      (linesNotThrough p).image (insert p) := by
  ext S
  rw [lookupIndex_iff, last_choices_line_plus]
  constructor
  · rintro ⟨hs,hkey⟩
    obtain ⟨L,hL,hm⟩ := mem_biUnion.mp hs
    obtain ⟨q,hq,he⟩ := mem_image.mp hm
    have hq' := (mem_sdiff.mp hq).2
    have hstar := star_key_for_line_plus L hL q hq'
    have heq : starKey q = starKey p := by rw [← hstar,he,hkey]
    have hqp := star_keys_distinct heq
    subst q
    exact mem_image.mpr ⟨L,mem_filter.mpr ⟨hL,hq'⟩,he⟩
  · intro hs
    obtain ⟨L,hL,he⟩ := mem_image.mp hs
    obtain ⟨hl,hp⟩ := mem_filter.mp hL
    exact ⟨mem_biUnion.mpr ⟨L,hl,mem_image.mpr ⟨p,mem_sdiff.mpr ⟨mem_univ p,hp⟩,he⟩⟩,
      by rw [← he]; exact star_key_for_line_plus L hl p hp⟩

theorem star_bucket_nine (p : Fin 13) :
    (lookupIndex (buildIndex (typedChoices 1) typedKey) (starKey p)).card=9 := by
  rw [star_bucket_eq,card_image_of_injOn]
  · exact nine_lines_not_through p
  · intro A ha B hb he
    have hA : p ∉ A := (mem_filter.mp ha).2
    have hB : p ∉ B := (mem_filter.mp hb).2
    have h := congrArg (fun S : Sig => S.erase p) he
    simpa [erase_insert,hA,hB] using h

#print axioms star_bucket_eq
#print axioms star_bucket_nine
#print axioms last_choices_line_plus
#print axioms star_key_for_line_plus
#print axioms last_key_range
#print axioms star_keys_distinct
#print axioms last_line_count
end DotLean001
