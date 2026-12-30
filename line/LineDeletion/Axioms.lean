/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Final checks. The build fails if the lower bound does not prove its fixed statement, or if a list of
axioms changes, for example because of a `sorry` or `native_decide` anywhere in a proof.
-/
import LineDeletion.FixedStatement
import LineDeletion.Theorems
import LineDeletion.Variants

namespace LineDeletion

/-- `lower_bound` proves the statement that was fixed before the proof. -/
theorem approved : FixedStatement := fun q hq X _ hX 𝓑 hsize hcover =>
  lower_bound q hq X hX 𝓑 hsize hcover

/-- info: 'LineDeletion.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_bound

/-- info: 'LineDeletion.approved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms approved

/-- info: 'LineDeletion.lower_bound_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_bound_family

/-- info: 'LineDeletion.isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLeast

/-- info: 'LineDeletion.coveringNumber_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coveringNumber_line

/-- info: 'LineDeletion.isLeast_117_39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLeast_117_39

/-- info: 'LineDeletion.coveringNumber_117_39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coveringNumber_117_39

-- the same lists, printed in the build output
#print axioms lower_bound
#print axioms approved
#print axioms lower_bound_family
#print axioms isLeast
#print axioms coveringNumber_line
#print axioms isLeast_117_39
#print axioms coveringNumber_117_39
#print axioms hypotheses_satisfiable

end LineDeletion
