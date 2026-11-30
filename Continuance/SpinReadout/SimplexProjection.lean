import Continuance.SpinReadout.PositivityProjection
import Mathlib.Topology.Order.IntermediateValue

/-!
# PUB05: clipping and shifting eigenvalues onto the probability simplex

A threshold whose clipped entries sum to one produces the nearest simplex
vector. Existence is proved for every finite nonempty real input, without
assuming normalization of the input or postulating an optimizer.
-/

namespace Continuance.SpinReadout

variable {ι : Type*} [Fintype ι]

def sourceSimplexClip (x : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => max (x i - t) 0

omit [Fintype ι] in
theorem source_simplex_clip_nonneg (x : ι → ℝ) (t : ℝ) (i : ι) :
    0 ≤ sourceSimplexClip x t i := le_max_right _ _

theorem source_simplex_clip_variational
    (x : ι → ℝ) (t : ℝ) (ht : (∑ i, sourceSimplexClip x t i) = 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : (∑ i, q i) = 1) :
    (∑ i, (x i - sourceSimplexClip x t i) * (q i - sourceSimplexClip x t i)) ≤ 0 := by
  have hi (i : ι) :
      (x i - sourceSimplexClip x t i) * (q i - sourceSimplexClip x t i) ≤
        t * (q i - sourceSimplexClip x t i) := by
    by_cases h : x i - t ≤ 0
    · have hp : sourceSimplexClip x t i = 0 := max_eq_right h
      rw [hp]
      have := hq i
      nlinarith
    · have hp : sourceSimplexClip x t i = x i - t :=
        max_eq_left (by linarith)
      rw [hp]
      nlinarith
  have hsum : (∑ i, (q i - sourceSimplexClip x t i)) = 0 := by
    rw [Finset.sum_sub_distrib, hs, ht, sub_self]
  calc
    _ ≤ ∑ i, t * (q i - sourceSimplexClip x t i) :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = t * ∑ i, (q i - sourceSimplexClip x t i) := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hsum, mul_zero]

theorem source_simplex_clip_pythagorean
    (x : ι → ℝ) (t : ℝ) (ht : (∑ i, sourceSimplexClip x t i) = 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : (∑ i, q i) = 1) :
    (∑ i, (sourceSimplexClip x t i - x i) ^ 2) +
      (∑ i, (q i - sourceSimplexClip x t i) ^ 2) ≤
        ∑ i, (q i - x i) ^ 2 := by
  have hv := source_simplex_clip_variational x t ht q hq hs
  have hid :
      (∑ i, ((q i - x i) ^ 2 - (sourceSimplexClip x t i - x i) ^ 2 -
        (q i - sourceSimplexClip x t i) ^ 2)) =
      -2 * ∑ i, (x i - sourceSimplexClip x t i) *
        (q i - sourceSimplexClip x t i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [Finset.sum_sub_distrib] at hid
  linarith

theorem source_simplex_clip_nearest
    (x : ι → ℝ) (t : ℝ) (ht : (∑ i, sourceSimplexClip x t i) = 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : (∑ i, q i) = 1) :
    (∑ i, (sourceSimplexClip x t i - x i) ^ 2) ≤ ∑ i, (q i - x i) ^ 2 := by
  have h := source_simplex_clip_pythagorean x t ht q hq hs
  have hn : 0 ≤ ∑ i, (q i - sourceSimplexClip x t i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

theorem source_simplex_threshold_exists [Nonempty ι] (x : ι → ℝ) :
    ∃ t : ℝ, (∑ i, sourceSimplexClip x t i) = 1 := by
  classical
  let L : ℝ := (∑ i, |x i|) + 1
  have hL : 0 < L := by
    have hn : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [L]
    linarith
  have hx (i : ι) : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  have hhigh : (∑ i, sourceSimplexClip x L i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply max_eq_right
    have := le_abs_self (x i)
    have := hx i
    dsimp [L]
    linarith
  have hlow : 1 ≤ ∑ i, sourceSimplexClip x (-L) i := by
    let i := Classical.choice (inferInstance : Nonempty ι)
    have hb : 1 ≤ sourceSimplexClip x (-L) i := by
      have := neg_abs_le (x i)
      have := hx i
      have hm : x i - (-L) ≤ sourceSimplexClip x (-L) i := le_max_left _ _
      dsimp [L] at hm
      linarith
    exact hb.trans (Finset.single_le_sum (fun j _ => source_simplex_clip_nonneg x (-L) j)
      (Finset.mem_univ i))
  have hc : Continuous (fun t : ℝ => ∑ i, sourceSimplexClip x t i) := by
    unfold sourceSimplexClip
    fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (show -L ≤ L by linarith)
    hc.continuousOn (show 1 ∈ Set.Icc (∑ i, sourceSimplexClip x L i)
      (∑ i, sourceSimplexClip x (-L) i) from ⟨by rw [hhigh]; norm_num, hlow⟩)
  exact ⟨t, ht⟩

end Continuance.SpinReadout
