import DotLean001.Coverage00
import DotLean001.Coverage01
import DotLean001.Coverage02
import DotLean001.Coverage03
import DotLean001.Coverage04
import DotLean001.Coverage05
import DotLean001.Coverage06
import DotLean001.Coverage07
import DotLean001.Coverage08
import DotLean001.Coverage09
import DotLean001.Coverage10
namespace DotLean001
theorem dot_zero_mem (i : Fin 121) (x : Point) (h : dot (normal i) (pointVec x)=0) : x ∈ explicitBlock i := by
  fin_cases i
  · exact cover00 (0 : Fin 11) x h
  · exact cover00 (1 : Fin 11) x h
  · exact cover00 (2 : Fin 11) x h
  · exact cover00 (3 : Fin 11) x h
  · exact cover00 (4 : Fin 11) x h
  · exact cover00 (5 : Fin 11) x h
  · exact cover00 (6 : Fin 11) x h
  · exact cover00 (7 : Fin 11) x h
  · exact cover00 (8 : Fin 11) x h
  · exact cover00 (9 : Fin 11) x h
  · exact cover00 (10 : Fin 11) x h
  · exact cover01 (0 : Fin 11) x h
  · exact cover01 (1 : Fin 11) x h
  · exact cover01 (2 : Fin 11) x h
  · exact cover01 (3 : Fin 11) x h
  · exact cover01 (4 : Fin 11) x h
  · exact cover01 (5 : Fin 11) x h
  · exact cover01 (6 : Fin 11) x h
  · exact cover01 (7 : Fin 11) x h
  · exact cover01 (8 : Fin 11) x h
  · exact cover01 (9 : Fin 11) x h
  · exact cover01 (10 : Fin 11) x h
  · exact cover02 (0 : Fin 11) x h
  · exact cover02 (1 : Fin 11) x h
  · exact cover02 (2 : Fin 11) x h
  · exact cover02 (3 : Fin 11) x h
  · exact cover02 (4 : Fin 11) x h
  · exact cover02 (5 : Fin 11) x h
  · exact cover02 (6 : Fin 11) x h
  · exact cover02 (7 : Fin 11) x h
  · exact cover02 (8 : Fin 11) x h
  · exact cover02 (9 : Fin 11) x h
  · exact cover02 (10 : Fin 11) x h
  · exact cover03 (0 : Fin 11) x h
  · exact cover03 (1 : Fin 11) x h
  · exact cover03 (2 : Fin 11) x h
  · exact cover03 (3 : Fin 11) x h
  · exact cover03 (4 : Fin 11) x h
  · exact cover03 (5 : Fin 11) x h
  · exact cover03 (6 : Fin 11) x h
  · exact cover03 (7 : Fin 11) x h
  · exact cover03 (8 : Fin 11) x h
  · exact cover03 (9 : Fin 11) x h
  · exact cover03 (10 : Fin 11) x h
  · exact cover04 (0 : Fin 11) x h
  · exact cover04 (1 : Fin 11) x h
  · exact cover04 (2 : Fin 11) x h
  · exact cover04 (3 : Fin 11) x h
  · exact cover04 (4 : Fin 11) x h
  · exact cover04 (5 : Fin 11) x h
  · exact cover04 (6 : Fin 11) x h
  · exact cover04 (7 : Fin 11) x h
  · exact cover04 (8 : Fin 11) x h
  · exact cover04 (9 : Fin 11) x h
  · exact cover04 (10 : Fin 11) x h
  · exact cover05 (0 : Fin 11) x h
  · exact cover05 (1 : Fin 11) x h
  · exact cover05 (2 : Fin 11) x h
  · exact cover05 (3 : Fin 11) x h
  · exact cover05 (4 : Fin 11) x h
  · exact cover05 (5 : Fin 11) x h
  · exact cover05 (6 : Fin 11) x h
  · exact cover05 (7 : Fin 11) x h
  · exact cover05 (8 : Fin 11) x h
  · exact cover05 (9 : Fin 11) x h
  · exact cover05 (10 : Fin 11) x h
  · exact cover06 (0 : Fin 11) x h
  · exact cover06 (1 : Fin 11) x h
  · exact cover06 (2 : Fin 11) x h
  · exact cover06 (3 : Fin 11) x h
  · exact cover06 (4 : Fin 11) x h
  · exact cover06 (5 : Fin 11) x h
  · exact cover06 (6 : Fin 11) x h
  · exact cover06 (7 : Fin 11) x h
  · exact cover06 (8 : Fin 11) x h
  · exact cover06 (9 : Fin 11) x h
  · exact cover06 (10 : Fin 11) x h
  · exact cover07 (0 : Fin 11) x h
  · exact cover07 (1 : Fin 11) x h
  · exact cover07 (2 : Fin 11) x h
  · exact cover07 (3 : Fin 11) x h
  · exact cover07 (4 : Fin 11) x h
  · exact cover07 (5 : Fin 11) x h
  · exact cover07 (6 : Fin 11) x h
  · exact cover07 (7 : Fin 11) x h
  · exact cover07 (8 : Fin 11) x h
  · exact cover07 (9 : Fin 11) x h
  · exact cover07 (10 : Fin 11) x h
  · exact cover08 (0 : Fin 11) x h
  · exact cover08 (1 : Fin 11) x h
  · exact cover08 (2 : Fin 11) x h
  · exact cover08 (3 : Fin 11) x h
  · exact cover08 (4 : Fin 11) x h
  · exact cover08 (5 : Fin 11) x h
  · exact cover08 (6 : Fin 11) x h
  · exact cover08 (7 : Fin 11) x h
  · exact cover08 (8 : Fin 11) x h
  · exact cover08 (9 : Fin 11) x h
  · exact cover08 (10 : Fin 11) x h
  · exact cover09 (0 : Fin 11) x h
  · exact cover09 (1 : Fin 11) x h
  · exact cover09 (2 : Fin 11) x h
  · exact cover09 (3 : Fin 11) x h
  · exact cover09 (4 : Fin 11) x h
  · exact cover09 (5 : Fin 11) x h
  · exact cover09 (6 : Fin 11) x h
  · exact cover09 (7 : Fin 11) x h
  · exact cover09 (8 : Fin 11) x h
  · exact cover09 (9 : Fin 11) x h
  · exact cover09 (10 : Fin 11) x h
  · exact cover10 (0 : Fin 11) x h
  · exact cover10 (1 : Fin 11) x h
  · exact cover10 (2 : Fin 11) x h
  · exact cover10 (3 : Fin 11) x h
  · exact cover10 (4 : Fin 11) x h
  · exact cover10 (5 : Fin 11) x h
  · exact cover10 (6 : Fin 11) x h
  · exact cover10 (7 : Fin 11) x h
  · exact cover10 (8 : Fin 11) x h
  · exact cover10 (9 : Fin 11) x h
  · exact cover10 (10 : Fin 11) x h
#print axioms dot_zero_mem
end DotLean001
