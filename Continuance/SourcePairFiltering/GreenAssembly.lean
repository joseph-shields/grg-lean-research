import Continuance.SourcePairFiltering.GreenFunction
import Continuance.SourcePairFiltering.FinitePinning

/-!
# Finite spectral assembly of the radial Green sectors

This checks the source's finite matrix calculation away from the point source.
`RootGreenBridge.lean` binds it to the concrete graph. The distributional
delta identity is proved separately in `GreenMatrixSpatialSource.lean`.
-/

namespace Continuance.SourcePairFiltering

variable {label sector : Type*}
variable [Fintype label] [DecidableEq label]
variable [Fintype sector] [DecidableEq sector]

omit [Fintype label] [DecidableEq label] [DecidableEq sector] in
private theorem spectral_kernel_add
    (projectors : sector → Matrix label label ℝ) (left right : sector → ℝ) :
    spectralKernel projectors (fun s => left s + right s) =
      spectralKernel projectors left + spectralKernel projectors right := by
  simp [spectralKernel, add_smul, Finset.sum_add_distrib]

omit [Fintype label] [DecidableEq label] [DecidableEq sector] in
private theorem spectral_kernel_smul
    (projectors : sector → Matrix label label ℝ) (scalar : ℝ)
    (coefficients : sector → ℝ) :
    spectralKernel projectors (fun s => scalar * coefficients s) =
      scalar • spectralKernel projectors coefficients := by
  simp [spectralKernel, Finset.smul_sum, smul_smul]

/-- The point Green matrix assembled from every declared spectral sector. -/
noncomputable def greenMatrix
    (projectors : sector → Matrix label label ℝ)
    (eigenvalue kappa : sector → ℝ) (eta radius : ℝ) :
    Matrix label label ℝ :=
  spectralKernel projectors (fun s =>
    yukawaRadial (kappa s) radius /
      (4 * Real.pi * (1 + eta * eigenvalue s)))

/-- The matrix made from the exact first radial derivatives of the sectors. -/
noncomputable def greenMatrixFirst
    (projectors : sector → Matrix label label ℝ)
    (eigenvalue kappa : sector → ℝ) (eta radius : ℝ) :
    Matrix label label ℝ :=
  spectralKernel projectors (fun s =>
    yukawaRadialFirst (kappa s) radius /
      (4 * Real.pi * (1 + eta * eigenvalue s)))

/-- The matrix made from the exact second radial derivatives of the sectors. -/
noncomputable def greenMatrixSecond
    (projectors : sector → Matrix label label ℝ)
    (eigenvalue kappa : sector → ℝ) (eta radius : ℝ) :
    Matrix label label ℝ :=
  spectralKernel projectors (fun s =>
    yukawaRadialSecond (kappa s) radius /
      (4 * Real.pi * (1 + eta * eigenvalue s)))

omit [Fintype label] [DecidableEq label] [DecidableEq sector] in
/-- The assembled first matrix is the actual radial derivative of the Green matrix. -/
theorem green_matrix_hasDerivAt
    (projectors : sector → Matrix label label ℝ)
    (eigenvalue kappa : sector → ℝ) (eta radius : ℝ)
    (radius_positive : 0 < radius) (i j : label) :
    HasDerivAt (fun r => greenMatrix projectors eigenvalue kappa eta r i j)
      (greenMatrixFirst projectors eigenvalue kappa eta radius i j) radius := by
  simp only [greenMatrix, greenMatrixFirst, spectralKernel,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun s _ =>
    ((yukawa_radial_hasDerivAt (kappa s) radius radius_positive).div_const
      (4 * Real.pi * (1 + eta * eigenvalue s))).mul_const (projectors s i j))
  simpa using h

omit [Fintype label] [DecidableEq label] [DecidableEq sector] in
/-- The assembled second matrix is the actual radial derivative of the first. -/
theorem green_matrix_first_hasDerivAt
    (projectors : sector → Matrix label label ℝ)
    (eigenvalue kappa : sector → ℝ) (eta radius : ℝ)
    (radius_positive : 0 < radius) (i j : label) :
    HasDerivAt (fun r => greenMatrixFirst projectors eigenvalue kappa eta r i j)
      (greenMatrixSecond projectors eigenvalue kappa eta radius i j) radius := by
  simp only [greenMatrixFirst, greenMatrixSecond, spectralKernel,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun s _ =>
    ((yukawa_radial_first_hasDerivAt (kappa s) radius radius_positive).div_const
      (4 * Real.pi * (1 + eta * eigenvalue s))).mul_const (projectors s i j))
  simpa using h

omit [Fintype label] [DecidableEq label] in
/-- Separating the zero eigenvalue gives the printed unscreened projector term. -/
theorem green_matrix_zero_plus_screened
    (projectors : sector → Matrix label label ℝ)
    (eigenvalue kappa : sector → ℝ) (eta radius : ℝ)
    (zeroSector : sector)
    (hzero : eigenvalue zeroSector = 0)
    (hkappa : kappa zeroSector = 0) :
    greenMatrix projectors eigenvalue kappa eta radius =
      (1 / (4 * Real.pi * radius)) • projectors zeroSector +
      ∑ s ∈ Finset.univ.erase zeroSector,
        (yukawaRadial (kappa s) radius /
          (4 * Real.pi * (1 + eta * eigenvalue s))) • projectors s := by
  unfold greenMatrix spectralKernel
  rw [← Finset.add_sum_erase Finset.univ
    (fun s => (yukawaRadial (kappa s) radius /
      (4 * Real.pi * (1 + eta * eigenvalue s))) • projectors s)
    (Finset.mem_univ zeroSector)]
  congr 1
  simp [hzero, hkappa, yukawaRadial]
  ring_nf

/-- Finite spectral assembly satisfies the complete matrix field equation at `R>0`. -/
theorem green_matrix_radial_equation
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t = if s = t then projectors s else 0)
    (eigenvalue kappa : sector → ℝ) (mu eta radius : ℝ)
    (radius_positive : 0 < radius)
    (kinetic_ne : ∀ s, 1 + eta * eigenvalue s ≠ 0)
    (kappa_square : ∀ s,
      kappa s ^ 2 = mu ^ 2 * eigenvalue s / (1 + eta * eigenvalue s)) :
    spectralKernel projectors (fun s => 1 + eta * eigenvalue s) *
        (-(greenMatrixSecond projectors eigenvalue kappa eta radius +
            (2 / radius) • greenMatrixFirst projectors eigenvalue kappa eta radius)) +
      (mu ^ 2) •
        (spectralKernel projectors eigenvalue *
          greenMatrix projectors eigenvalue kappa eta radius) = 0 := by
  let denominator (s : sector) := 4 * Real.pi * (1 + eta * eigenvalue s)
  have hnegative :
      -(greenMatrixSecond projectors eigenvalue kappa eta radius +
          (2 / radius) • greenMatrixFirst projectors eigenvalue kappa eta radius) =
        spectralKernel projectors (fun s =>
          -(yukawaRadialSecond (kappa s) radius +
              2 / radius * yukawaRadialFirst (kappa s) radius) /
            denominator s) := by
    rw [greenMatrixSecond, greenMatrixFirst]
    rw [← spectral_kernel_smul projectors (2 / radius), ← spectral_kernel_add]
    rw [← neg_one_smul ℝ]
    rw [← spectral_kernel_smul projectors (-1)]
    congr 1
    funext s
    simp only [denominator]
    ring
  rw [hnegative]
  rw [spectral_kernel_product projectors orthogonal]
  rw [greenMatrix]
  rw [spectral_kernel_product projectors orthogonal]
  rw [← spectral_kernel_smul projectors (mu ^ 2)]
  rw [← spectral_kernel_add]
  apply Finset.sum_eq_zero
  intro s _
  have hsector := sector_radial_field_equation_away_from_source
    mu eta (eigenvalue s) (kappa s) radius radius_positive
    (kinetic_ne s) (kappa_square s)
  have hcoefficient :
      (1 + eta * eigenvalue s) *
          (-(yukawaRadialSecond (kappa s) radius +
              2 / radius * yukawaRadialFirst (kappa s) radius) / denominator s) +
        mu ^ 2 * (eigenvalue s *
          (yukawaRadial (kappa s) radius /
            (4 * Real.pi * (1 + eta * eigenvalue s)))) = 0 := by
    dsimp [denominator]
    calc
      _ = ((1 + eta * eigenvalue s) *
          (-(yukawaRadialSecond (kappa s) radius +
              2 / radius * yukawaRadialFirst (kappa s) radius)) +
          mu ^ 2 * eigenvalue s * yukawaRadial (kappa s) radius) /
            (4 * Real.pi * (1 + eta * eigenvalue s)) := by ring
      _ = 0 := by rw [hsector]; simp
  simp only [hcoefficient, zero_smul]

end Continuance.SourcePairFiltering
