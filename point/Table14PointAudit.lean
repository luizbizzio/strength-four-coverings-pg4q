-- Axiom audit for the point names of Table 14.2 of the paper.
-- It only prints; it proves nothing and changes no proof file.
-- Run from this folder after the build: lake env lean Table14PointAudit.lean
import DotLean003.RowExactAll
import DotLean003.RowExactGE4
import DotLean003.FamilyQ3
#print axioms DotLean003.RowPointGlobal.C_strength4_lower_expanded_row
#print axioms DotLean003.UnifiedPointGlobal.C_strength4_lower_point_only
#print axioms DotLean003.C_strength4_lower_expanded
#print axioms DotLean001.C120_exact
#print axioms DotLean003.RowPointGlobal.C_strength4_exact_all_row
#print axioms DotLean003.C_strength4_exact_all
#print axioms DotLean003.C_strength4_upper
#print axioms DotLean003.UnifiedOverlap.Source.multiplicity
#print axioms DotLean003.UnifiedOverlap.overlap
#print axioms DotLean003.UnifiedOverlap.PointAdapter.point_overlap_any
#check @DotLean003.RowPointGlobal.C_strength4_lower_expanded_row
#check @DotLean003.UnifiedPointGlobal.C_strength4_lower_point_only
#check @DotLean003.C_strength4_lower_expanded
#check @DotLean001.C120_exact
#check @DotLean003.RowPointGlobal.C_strength4_exact_all_row
#check @DotLean003.C_strength4_exact_all
#check @DotLean003.C_strength4_upper
#check @DotLean003.UnifiedOverlap.Source.multiplicity
#check @DotLean003.UnifiedOverlap.overlap
#check @DotLean003.UnifiedOverlap.PointAdapter.point_overlap_any
