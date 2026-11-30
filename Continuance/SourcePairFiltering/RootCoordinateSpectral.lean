import Continuance.SourcePairFiltering.RootCoordinateEigen
import Continuance.SourcePairFiltering.RootClassRegularity

/-!
# PUB04 actual root-graph action on coordinate signals

The eight doubled-coordinate functions are explicit eigenvectors of the
source graph adjacency and Laplacian. This identifies the level-28
eigenspace directions, not yet the full printed rank-eight projector.
-/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable def rootCoordinateVector (t : Fin 8) : Fin 240 → ℝ :=
  fun i => rootCoord i t

noncomputable def rootGraphLaplacian : Matrix (Fin 240) (Fin 240) ℝ :=
  (56 : ℝ) • (1 : Matrix (Fin 240) (Fin 240) ℝ) - rootAdjacency

/-- Exact Gram matrix of the eight doubled-coordinate functions. -/
theorem root_coordinate_gram_int : ∀ s t : Fin 8,
    (∑ i : Fin 240, rootCoord i s * rootCoord i t) =
      if s = t then 240 else 0 := by
  decide

theorem root_coordinate_gram (s t : Fin 8) :
    (∑ i : Fin 240, rootCoordinateVector s i * rootCoordinateVector t i) =
      if s = t then (240 : ℝ) else 0 := by
  have h := root_coordinate_gram_int s t
  have hr :
      (∑ i : Fin 240, (rootCoord i s : ℝ) * (rootCoord i t : ℝ)) =
        if s = t then (240 : ℝ) else 0 := by
    exact_mod_cast h
  simpa [rootCoordinateVector] using hr

noncomputable def rootCoordinateSynthesis (a : Fin 8 → ℝ) : Fin 240 → ℝ :=
  fun i => ∑ t, a t * rootCoordinateVector t i

theorem root_coordinate_synthesis_left_inverse (a : Fin 8 → ℝ) (s : Fin 8) :
    (∑ i, rootCoordinateVector s i * rootCoordinateSynthesis a i) / 240 =
      a s := by
  calc
    (∑ i, rootCoordinateVector s i * rootCoordinateSynthesis a i) / 240 =
        (∑ t, a t *
          (∑ i, rootCoordinateVector s i * rootCoordinateVector t i)) / 240 := by
            simp only [rootCoordinateSynthesis, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro t _
            apply Finset.sum_congr rfl
            intro i _
            ring
    _ = a s := by
          simp_rw [root_coordinate_gram]
          simp

theorem root_coordinate_synthesis_injective :
    Function.Injective rootCoordinateSynthesis := by
  intro a b h
  funext s
  have ha := root_coordinate_synthesis_left_inverse a s
  have hb := root_coordinate_synthesis_left_inverse b s
  rw [h] at ha
  exact ha.symm.trans hb

theorem root_adjacency_coordinate_eigen (t : Fin 8) :
    rootAdjacency.mulVec (rootCoordinateVector t) =
      (28 : ℝ) • rootCoordinateVector t := by
  funext i
  have h := root_coordinate_neighbor_sum i t
  have hreal :
      (∑ k : Fin 240,
        if rootRelation i k = 1 then (rootCoord k t : ℝ) else 0) =
        28 * (rootCoord i t : ℝ) := by
    exact_mod_cast h
  simpa [Matrix.mulVec, dotProduct, rootCoordinateVector, rootAdjacency]
    using hreal

theorem root_laplacian_coordinate_eigen (t : Fin 8) :
    rootGraphLaplacian.mulVec (rootCoordinateVector t) =
      (28 : ℝ) • rootCoordinateVector t := by
  calc
    rootGraphLaplacian.mulVec (rootCoordinateVector t) =
        (56 : ℝ) • rootCoordinateVector t -
          rootAdjacency.mulVec (rootCoordinateVector t) := by
            simp [rootGraphLaplacian, Matrix.sub_mulVec,
              Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = (56 : ℝ) • rootCoordinateVector t -
          (28 : ℝ) • rootCoordinateVector t := by
            rw [root_adjacency_coordinate_eigen]
    _ = (28 : ℝ) • rootCoordinateVector t := by
          rw [← sub_smul]
          norm_num

end Continuance.SourcePairFiltering
