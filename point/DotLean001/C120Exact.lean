import DotLean001.FinalAssemblyConditional
import DotLean001.ActualChargeOrderedLift
import DotLean001.ActualLineCapacityFinal
open Finset
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

theorem no_hypothetical_120_covering (B : Family 120) (h : IsCovering B) : False := by
  have hplane := actual_tight_link_canonical B h
  apply no_120_covering_from_charge B h (actualOrderedPointCharge B)
  · exact actual_full_charge_allocation B h hplane
  · intro p hp hpos
    exact (actual_ordered_positive_capacity B h hplane p hp hpos).1
  · intro p hp hge
    exact (actual_ordered_positive_capacity B h hplane p hp (by omega)).2 hge

theorem C120_exact :
    coveringNumber 120 40 4 = 121 :=
  exact_from_no_120 no_hypothetical_120_covering

#print axioms C120_exact
end DotLean001
