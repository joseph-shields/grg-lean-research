import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# PUB03 squared-distance polarization

The source's tangent-space distance readings determine every entry of the
actual coordinate Gram matrix. A column of `X` is one labelled probe vector
relative to the reference observer; squared distances are coordinate sums.
-/

namespace Continuance.TidalReconstruction

/-- Squared distance from the reference observer to probe `i`. -/
def referenceDistanceSquared {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : ℝ :=
  ∑ k : Fin d, (X k i) ^ 2

/-- Squared distance between the labelled probe vectors `i` and `j`. -/
def pairDistanceSquared {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : ℝ :=
  ∑ k : Fin d, (X k i - X k j) ^ 2

/-- The source's polarization formula for each entry of `XᵀX`. -/
theorem gram_entry_from_squared_distances {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (X.transpose * X) i j =
      (referenceDistanceSquared X i + referenceDistanceSquared X j -
        pairDistanceSquared X i j) / 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    referenceDistanceSquared, pairDistanceSquared]
  simp_rw [sub_sq]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Swapping the two probe labels leaves their squared separation unchanged. -/
theorem pair_distance_squared_comm {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    pairDistanceSquared X i j = pairDistanceSquared X j i := by
  unfold pairDistanceSquared
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The three reference and three pairwise squared readings determine the
entire three-dimensional coordinate Gram matrix. -/
theorem gram_eq_of_six_squared_distances
    (X Y : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : referenceDistanceSquared X 0 = referenceDistanceSquared Y 0)
    (h1 : referenceDistanceSquared X 1 = referenceDistanceSquared Y 1)
    (h2 : referenceDistanceSquared X 2 = referenceDistanceSquared Y 2)
    (h01 : pairDistanceSquared X 0 1 = pairDistanceSquared Y 0 1)
    (h02 : pairDistanceSquared X 0 2 = pairDistanceSquared Y 0 2)
    (h12 : pairDistanceSquared X 1 2 = pairDistanceSquared Y 1 2) :
    X.transpose * X = Y.transpose * Y := by
  have hRef : ∀ i : Fin 3,
      referenceDistanceSquared X i = referenceDistanceSquared Y i := by
    intro i
    fin_cases i <;> assumption
  have hPair : ∀ i j : Fin 3,
      pairDistanceSquared X i j = pairDistanceSquared Y i j := by
    have reverse (i j : Fin 3)
        (h : pairDistanceSquared X i j = pairDistanceSquared Y i j) :
        pairDistanceSquared X j i = pairDistanceSquared Y j i := by
      rw [pair_distance_squared_comm X j i,
        pair_distance_squared_comm Y j i]
      exact h
    intro i j
    fin_cases i <;> fin_cases j
    · simp [pairDistanceSquared]
    · exact h01
    · exact h02
    · exact reverse 0 1 h01
    · simp [pairDistanceSquared]
    · exact h12
    · exact reverse 0 2 h02
    · exact reverse 1 2 h12
    · simp [pairDistanceSquared]
  ext i j
  rw [gram_entry_from_squared_distances X i j,
    gram_entry_from_squared_distances Y i j,
    hRef i, hRef j, hPair i j]

end Continuance.TidalReconstruction
