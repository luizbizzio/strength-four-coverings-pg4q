import DotLean001.TypedLastIndex
import DotLean001.ChoiceCount5
import DotLean001.ChoiceCount6
import DotLean001.ChoiceCount7
import DotLean001.ChoiceCount8
import DotLean001.ChoiceCount9
open Finset
namespace DotLean001
theorem choices1_exact_count : (typedChoices 1).card=117 := by
  rw [last_choices_line_plus,last_line_count]
theorem raw_product_9751 :
    ((typedPrefixes 9 7 5).product (typedChoices 1)).card=6406452 := by
  simp [typedPrefixes,card_product,choices1_exact_count,choices9_count,choices7_count,choices5_count]
theorem raw_product_9661 :
    ((typedPrefixes 9 6 6).product (typedChoices 1)).card=9570132 := by
  simp [typedPrefixes,card_product,choices1_exact_count,choices9_count,choices6_count]
theorem raw_product_8851 :
    ((typedPrefixes 8 8 5).product (typedChoices 1)).card=13880646 := by
  simp [typedPrefixes,card_product,choices1_exact_count,choices8_count,choices5_count]
theorem raw_product_total :
   ((typedPrefixes 9 7 5).product (typedChoices 1)).card+
   ((typedPrefixes 9 6 6).product (typedChoices 1)).card+
   ((typedPrefixes 8 8 5).product (typedChoices 1)).card=29857230 := by
  rw [raw_product_9751,raw_product_9661,raw_product_8851]
#print axioms raw_product_total
end DotLean001
