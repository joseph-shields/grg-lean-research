import Continuance.SourcePairFiltering.RootPinningConcrete

/-!
# PUB04 unnumbered single-defect stationary profile

The column of the shifted graph resolvent is an exact eigenvector of the
single-defect operator in the working paper. The generic rank-one identity
is instantiated for the actual 240-root Laplacian and resolvent.
-/

namespace Continuance.SourcePairFiltering
variable {label : Type*} [Fintype label] [DecidableEq label]

private def defectVector (G : Matrix label label ℝ) (i : label) : label → ℝ :=
  G.mulVec (Pi.single i 1)

theorem resolvent_column_defect_eigenstate
    (L G : Matrix label label ℝ) (a : ℝ) (i : label)
    (inverse : (L + a • (1 : Matrix label label ℝ)) * G = 1)
    (hdiag : G i i ≠ 0) :
    (L - (G i i)⁻¹ • Matrix.single i i (1 : ℝ)).mulVec
        (defectVector G i) =
      (-a) • defectVector G i := by
  let ψ := defectVector G i
  have hψ : (L + a • (1 : Matrix label label ℝ)).mulVec ψ = Pi.single i 1 := by
    change (L + a • (1 : Matrix label label ℝ)).mulVec
      (G.mulVec (Pi.single i 1)) = Pi.single i 1
    rw [Matrix.mulVec_mulVec, inverse, Matrix.one_mulVec]
  have hψi : ψ i = G i i := by
    simp [ψ, defectVector, Matrix.mulVec_single]
  have heq (j : label) :
      L.mulVec ψ j + a * ψ j = (if j = i then (1 : ℝ) else 0) := by
    have h := congrArg (fun v : label → ℝ => v j) hψ
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.single_apply] using h
  ext j
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change L.mulVec ψ j - (G i i)⁻¹ *
      ((Matrix.single i i (1 : ℝ)).mulVec ψ) j = -a * ψ j
  have hsingle : ((Matrix.single i i (1 : ℝ)).mulVec ψ) j =
      if j = i then ψ i else 0 := by
    simp [Matrix.single_mulVec, Function.update_apply]
  rw [hsingle]
  by_cases hj : j = i
  · subst j
    simp only [ite_true]
    rw [hψi]
    have h := heq i
    simp at h
    rw [hψi] at h
    rw [inv_mul_cancel₀ hdiag]
    linarith
  · simp [hj]
    have h := heq j
    simp [hj] at h
    linarith

theorem root_shifted_laplacian_resolvent_inverse (a : ℝ) (ha : 0 < a) :
    (rootGraphLaplacian + a • (1 : Matrix (Fin 240) (Fin 240) ℝ)) *
      rootSpectralResolvent a = 1 := by
  have h := (root_spectral_resolvent_inverse a ha).1
  have hL : rootGraphLaplacian + a • (1 : Matrix (Fin 240) (Fin 240) ℝ) =
      (56 + a) • (1 : Matrix (Fin 240) (Fin 240) ℝ) - rootAdjacency := by
    simp [rootGraphLaplacian, add_smul]
    abel
  rw [hL]
  exact h

theorem root_single_defect_eigenstate (a : ℝ) (ha : 0 < a) (i : Fin 240) :
    (rootGraphLaplacian - ((rootSpectralResolvent a) i i)⁻¹ •
      Matrix.single i i (1 : ℝ)).mulVec
      (defectVector (rootSpectralResolvent a) i) =
        (-a) • defectVector (rootSpectralResolvent a) i := by
  have hdiag : (rootSpectralResolvent a) i i ≠ 0 :=
    ne_of_gt (root_spectral_resolvent_entry_positive a ha i i)
  exact resolvent_column_defect_eigenstate rootGraphLaplacian
    (rootSpectralResolvent a) a i
    (root_shifted_laplacian_resolvent_inverse a ha) hdiag
end Continuance.SourcePairFiltering
