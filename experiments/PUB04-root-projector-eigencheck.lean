import Continuance.SourcePairFiltering.RootGeometry

/-!
# Exact root-graph spectral coefficient certificates

EXPERIMENT STATUS: not included in the verified Lean library. The
whole-table `native_decide` below was interrupted after 120 seconds of
CPU time without a result. No eigenvalue or projector certificate is
claimed from this file. Retained only as the exact attempted statement
for a future optimized finite proof.

The integer table below is the source table before casting to real
projector entries. The finite eigenvalue test uses exact arithmetic
on all 240² ordered root pairs and all five proposed eigensectors.
-/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000

def rootSpectralLevel : Fin 5 → ℤ := ![0, 28, 48, 58, 60]

def rootCoefficientInt : Fin 5 → Fin 5 → ℤ :=
  ![![1, 1, 1, 1, 1],
    ![8, 4, 0, -4, -8],
    ![35, 5, -5, 5, 35],
    ![112, -4, 0, 4, -112],
    ![84, -6, 4, -6, 84]]

def rootAdjacency (i j : Fin 240) : ℤ :=
  if rootRelation i j = 1 then 1 else 0

/-- Every printed coefficient row obeys the proposed graph Laplacian
eigenvalue equation, checked in exact integer arithmetic. -/
theorem root_coefficient_laplacian_eigen_equation :
    ∀ l : Fin 5, ∀ i j : Fin 240,
      56 * rootCoefficientInt l (rootRelation i j) -
        (∑ k, rootAdjacency i k * rootCoefficientInt l (rootRelation k j)) =
          rootSpectralLevel l * rootCoefficientInt l (rootRelation i j) := by
  native_decide

end Continuance.SourcePairFiltering
