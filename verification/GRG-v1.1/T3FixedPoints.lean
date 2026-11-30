import Continuance.GRG.GoldenContinuation

-- Supplemental v1.1 bindings: run separately from the immutable v0.15 receipt.
#print axioms Continuance.GRG.ratio_update_fixed_iff
#print axioms Continuance.GRG.positive_ratio_fixed_iff

-- The manuscript's positive fixed ratio exists and is unique.
example : ∃! x : ℝ, 0 < x ∧ Continuance.GRG.ratioUpdate x = x := by
  refine ⟨Continuance.GRG.goldenShare, ⟨?_, Continuance.GRG.golden_share_fixed⟩, ?_⟩
  · exact inv_pos.mpr Real.goldenRatio_pos
  · intro x hx
    exact (Continuance.GRG.positive_ratio_fixed_iff x hx.1).mp hx.2
