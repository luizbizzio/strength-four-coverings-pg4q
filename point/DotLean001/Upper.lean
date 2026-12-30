import DotLean001.UpperRelation
namespace DotLean001
theorem explicit_upper : ∃ B : Family 121, IsCovering B := by
  refine ⟨explicitBlock, explicitBlock_card, ?_⟩
  intro S hs
  obtain ⟨n, hne, hn⟩ := orthogonal_to_four S hs pointVec
  obtain ⟨i, hi | hi⟩ := normalizes n hne
  · refine ⟨i, ?_⟩
    intro x hx
    apply dot_zero_mem
    rw [hi]
    exact hn x hx
  · refine ⟨i, ?_⟩
    intro x hx
    apply dot_zero_mem
    rw [hi, dot_neg, hn x hx, neg_zero]
#print axioms explicit_upper
end DotLean001
