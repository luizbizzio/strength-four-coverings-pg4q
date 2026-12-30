import DotLean001.NormPrefix9751Part0
namespace DotLean001
set_option maxRecDepth 12000
set_option maxHeartbeats 0
def normalizedWitnesses9751 : List PrefixWitness := prefixPart9751_0
theorem normalizedWitnesses9751_valid : normalizedWitnesses9751.all (prefixWitnessValid 9 7 normalizedPrefix9751)=true := by
  simp [normalizedWitnesses9751,List.all_append,prefixPart9751_0_valid]
def prefixCodes9751 : List Nat := [141214768240,329501125894,392263245112,413183951518,420157520320,422482043254,423256884232,423515164558,423601258000,423629955814,423639521752,423642710398,894360198856,957122318074,978043024480,985016593282,987341116216,988115957194,988374237520,988460330962,988489028776,988498594714,988501783360,1145408675728,1166329382134,1173302950936,1175627473870,1176402314848,1176660595174,1176746688616,1176775386430,1176784952368,1176788141014,1229091501352,1236065070154,1238389593088,1239164434066,1239422714392,1239508807834,1239537505648,1239547071586,1239550260232,1256985776560,1259310299494,1260085140472,1260343420798,1260429514240,1260458212054,1260467777992,1260470966638,1266283868296,1267058709274,1267316989600,1267403083042,1267431780856,1267441346794,1267444535440,1269383232208,1269641512534,1269727605976,1269756303790,1269765869728,1269769058374,1270416353512,1270502446954,1270531144768,1270540710706,1270543899352,1270760727280,1270789425094,1270798991032,1270802179678,1270875518536,1270885084474,1270888273120,1270913782288,1270916970934,1270926536872]
theorem prefixCodes9751_exact : (normalizedWitnesses9751.map Prod.fst).map pairCode=prefixCodes9751 := by decide
theorem normalizedWitnesses9751_nodup : ((normalizedWitnesses9751.map Prod.fst).map pairCode).Nodup := by
  rw [prefixCodes9751_exact]
  decide
theorem normalizedWitnesses9751_card : (((typedChoices 9).product (typedChoices 7)).card)≤(targetPairs normalizedWitnesses9751).card := by
  rw [target_pairs_card _ normalizedWitnesses9751_nodup]
  change ((typedChoices 9 ×ˢ typedChoices 7).card) ≤ normalizedWitnesses9751.length
  rw [Finset.card_product,choices9_count,choices7_count]
  decide
attribute [local irreducible] typedIndexed typedChoices restrictedIndex normalizedWitnesses9751
set_option linter.constructorNameAsVariable false
theorem normalize9751 (x : Prefix×Sig) (hx : x∈typedIndexed 9 7 5 1) :
  ∃ w : List (Fin 9), wordTuple w x∈restrictedIndex normalizedPrefix9751 5 1 :=
  normalize_tuple 9 7 5 normalizedPrefix9751 normalizedWitnesses9751 normalizedWitnesses9751_valid normalizedWitnesses9751_card x hx
#print axioms normalize9751
end DotLean001
