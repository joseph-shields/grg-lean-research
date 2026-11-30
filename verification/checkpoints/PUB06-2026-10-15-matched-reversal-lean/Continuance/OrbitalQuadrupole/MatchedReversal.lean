import Continuance.OrbitalQuadrupole.IcosahedralRetainedEigenvalues
import Continuance.OrbitalQuadrupole.IcosahedralCovariance

/-!
# PUB06 Proposition 6.1: paired orientation

The exact normalized source model has odd quadrupole and even common-rotation
signals under a reversed orbital normal. The matched-pair algebra and the
two-plane rotation recovery and six-plane projection sum are proved for actual
vector readings. The noise model below states the pair moments explicitly.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- Reversing the orbital normal reverses the normalized quadrupole plane
reading. -/
theorem plane_readout_reverse_normal (Q : stfSubspace) (n : Vector3) :
    planeReadout Q.val (-n) = -planeReadout Q.val n := by
  ext i
  simp [planeReadout, planeProjection, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

/-- The common-rotation tangent projection is even under normal reversal. -/
theorem plane_projection_reverse_normal (n w : Vector3) :
    planeProjection (-n) w = planeProjection n w := by
  ext i
  simp [planeProjection, dotProduct, Fin.sum_univ_three]
  ring

/-- The positive-orientation normalized record in the paper's matched model. -/
def pairedPositive (Q : stfSubspace) (w n : Vector3) (b : ℝ) : Vector3 :=
  planeReadout Q.val n + b • planeProjection n w

/-- The negative-orientation normalized record after the source's
matched-orbit normalization. -/
def pairedNegative (Q : stfSubspace) (w n : Vector3) (b : ℝ) : Vector3 :=
  -planeReadout Q.val n + b • planeProjection n w

/-- The source's odd half-difference isolates the actual tangent reading. -/
theorem paired_odd_recovers_plane_readout
    (Q : stfSubspace) (w n : Vector3) (b : ℝ) :
    (1/2:ℝ) • (pairedPositive Q w n b - pairedNegative Q w n b) =
      planeReadout Q.val n := by
  ext i
  simp [pairedPositive, pairedNegative, Pi.smul_apply]
  ring

/-- The source's even half-sum isolates the common-rotation projection. -/
theorem paired_even_recovers_rotation_projection
    (Q : stfSubspace) (w n : Vector3) (b : ℝ) :
    (1/2:ℝ) • (pairedPositive Q w n b + pairedNegative Q w n b) =
      b • planeProjection n w := by
  ext i
  simp [pairedPositive, pairedNegative, Pi.smul_apply]
  ring

/-- The measured positive record adds a tangent error to the source signal. -/
def pairedPositiveNoisy (Q : stfSubspace) (w n e : Vector3)
    (b : ℝ) : Vector3 := pairedPositive Q w n b + e

/-- The measured negative record uses the same normalized convention. -/
def pairedNegativeNoisy (Q : stfSubspace) (w n e : Vector3)
    (b : ℝ) : Vector3 := pairedNegative Q w n b + e

theorem paired_odd_noisy_readout (Q : stfSubspace)
    (w n eplus eminus : Vector3) (b : ℝ) :
    (1/2:ℝ) •
      (pairedPositiveNoisy Q w n eplus b -
        pairedNegativeNoisy Q w n eminus b) =
      planeReadout Q.val n + (1/2:ℝ) • (eplus - eminus) := by
  ext i
  simp [pairedPositiveNoisy, pairedNegativeNoisy,
    pairedPositive, pairedNegative, Pi.smul_apply]
  ring

theorem paired_even_noisy_readout (Q : stfSubspace)
    (w n eplus eminus : Vector3) (b : ℝ) :
    (1/2:ℝ) •
      (pairedPositiveNoisy Q w n eplus b +
        pairedNegativeNoisy Q w n eminus b) =
      b • planeProjection n w + (1/2:ℝ) • (eplus + eminus) := by
  ext i
  simp [pairedPositiveNoisy, pairedNegativeNoisy,
    pairedPositive, pairedNegative, Pi.smul_apply]
  ring

/-- Equality of the odd records on a complete nodal design determines the
STF tensor. Completeness is the actual planeObservation injectivity, which
the earlier source-matched geometry theorem characterizes. -/
theorem paired_odd_complete_design_recovers_tensor
    {ι : Type*} (ell : ι → Vector3)
    (hcomplete : Function.Injective (planeObservation ell))
    (Q R : stfSubspace) (w : Vector3) (b : ℝ)
    (hodd : ∀ i,
      (1/2:ℝ) •
        (pairedPositive Q w (ell i) b - pairedNegative Q w (ell i) b) =
      (1/2:ℝ) •
        (pairedPositive R w (ell i) b - pairedNegative R w (ell i) b)) :
    Q = R := by
  apply hcomplete
  funext i
  have hi := hodd i
  rw [paired_odd_recovers_plane_readout,
    paired_odd_recovers_plane_readout] at hi
  exact hi

/-- A vector with identical tangent projections at two independent normals
is unique. Unit normality is only needed to interpret the maps as physical
orthogonal projections, not for this algebraic injectivity step. -/
theorem two_plane_projections_injective
    (n m : Vector3) (hli : LinearIndependent ℝ ![n,m]) :
    Function.Injective (fun w : Vector3 =>
      (planeProjection n w, planeProjection m w)) := by
  intro w v h
  have hn : w - v = ((n ⬝ᵥ w) - (n ⬝ᵥ v)) • n := by
    ext i
    have hi := congrFun (congrArg Prod.fst h) i
    simp [planeProjection, Pi.sub_apply, Pi.smul_apply] at hi ⊢
    linarith
  have hm : w - v = ((m ⬝ᵥ w) - (m ⬝ᵥ v)) • m := by
    ext i
    have hi := congrFun (congrArg Prod.snd h) i
    simp [planeProjection, Pi.sub_apply, Pi.smul_apply] at hi ⊢
    linarith
  have hcoeff := hli.eq_zero_of_pair' (hn.symm.trans hm)
  have hd : w - v = 0 := by rw [hn, hcoeff.1, zero_smul]
  exact sub_eq_zero.mp hd

/-- Two nonparallel unit planes recover the common rotation from the even
records when the shared calibration factor is nonzero. -/
theorem paired_even_two_nonparallel_recover_rotation
    (n m : Vector3) (hnunit : n ⬝ᵥ n = 1)
    (hnotparallel : ∀ c : ℝ, c • n ≠ m)
    (b : ℝ) (hb : b ≠ 0) (Q : stfSubspace)
    (w v : Vector3)
    (heven_n : (1/2:ℝ) •
      (pairedPositive Q w n b + pairedNegative Q w n b) =
      (1/2:ℝ) •
      (pairedPositive Q v n b + pairedNegative Q v n b))
    (heven_m : (1/2:ℝ) •
      (pairedPositive Q w m b + pairedNegative Q w m b) =
      (1/2:ℝ) •
      (pairedPositive Q v m b + pairedNegative Q v m b)) :
    w = v := by
  have hn0 : n ≠ 0 := by
    intro hz
    simp [hz] at hnunit
  have hli : LinearIndependent ℝ ![n,m] :=
    (LinearIndependent.pair_iff' hn0).mpr hnotparallel
  have hcancel : Function.Injective (fun x : Vector3 => b • x) :=
    smul_right_injective Vector3 hb
  apply two_plane_projections_injective n m hli
  apply Prod.ext
  · rw [paired_even_recovers_rotation_projection,
      paired_even_recovers_rotation_projection] at heven_n
    change planeProjection n w = planeProjection n v
    exact hcancel heven_n
  · rw [paired_even_recovers_rotation_projection,
      paired_even_recovers_rotation_projection] at heven_m
    change planeProjection m w = planeProjection m v
    exact hcancel heven_m

/-- The six printed normals give the exact source matrix identity
`sum (I - n_i n_iᵀ) = 4 I`. -/
theorem ico_six_plane_projection_matrix_sum :
    (∑ i : Fin 6,
      ((1 : Tensor3) - vecMulVec (icoAxis i) (icoAxis i))) =
      (4:ℝ) • (1 : Tensor3) := by
  ext a b
  have hsecond := congrFun (congrFun ico_second_moment a) b
  simp only [Matrix.sum_apply, Matrix.sub_apply,
    Matrix.smul_apply] at hsecond ⊢
  rw [Finset.sum_sub_distrib]
  have hone : (∑ _i : Fin 6, (1 : Tensor3) a b) =
      6 * (1 : Tensor3) a b := by
    simp
  rw [hone, hsecond]
  ring

/-- The same identity applied to a common rotation vector. -/
theorem ico_six_plane_projection_sum (w : Vector3) :
    (∑ i : Fin 6, planeProjection (icoAxis i) w) =
      (4:ℝ) • w := by
  simp_rw [← plane_projection_matrix]
  rw [← Matrix.sum_mulVec, ico_six_plane_projection_matrix_sum]
  simp [Matrix.smul_mulVec]

/-- The six even records reconstruct the common rotation through the
source's `4b` normal-equation factor. -/
theorem ico_six_even_rotation_inverse (w : Vector3)
    (b : ℝ) (hb : b ≠ 0) :
    (1/(4*b):ℝ) •
      (∑ i : Fin 6, b • planeProjection (icoAxis i) w) = w := by
  rw [← Finset.smul_sum, ico_six_plane_projection_sum]
  simp [smul_smul]
  field_simp
  simp

/-- Noise in the odd half-difference of the two normalized records. -/
noncomputable def pairedOddNoise (eplus eminus : Fin 6 → Vector3)
    (i : Fin 6) : Vector3 :=
  (1/2:ℝ) • (eplus i - eminus i)

/-- Noise in the even half-sum of the two normalized records. -/
noncomputable def pairedEvenNoise (eplus eminus : Fin 6 → Vector3)
    (i : Fin 6) : Vector3 :=
  (1/2:ℝ) • (eplus i + eminus i)

theorem paired_odd_noise_tangent (eplus eminus : Fin 6 → Vector3)
    (hplus : ∀ i, icoAxis i ⬝ᵥ eplus i = 0)
    (hminus : ∀ i, icoAxis i ⬝ᵥ eminus i = 0)
    (i : Fin 6) :
    icoAxis i ⬝ᵥ pairedOddNoise eplus eminus i = 0 := by
  simp only [pairedOddNoise, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, Pi.sub_apply] at *
  linear_combination (1/2:ℝ) * hplus i - (1/2:ℝ) * hminus i

theorem paired_even_noise_tangent (eplus eminus : Fin 6 → Vector3)
    (hplus : ∀ i, icoAxis i ⬝ᵥ eplus i = 0)
    (hminus : ∀ i, icoAxis i ⬝ᵥ eminus i = 0)
    (i : Fin 6) :
    icoAxis i ⬝ᵥ pairedEvenNoise eplus eminus i = 0 := by
  simp only [pairedEvenNoise, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, Pi.add_apply] at *
  linear_combination (1/2:ℝ) * hplus i + (1/2:ℝ) * hminus i

theorem paired_odd_noise_dot (eplus eminus : Fin 6 → Vector3)
    (i : Fin 6) (u : Vector3) :
    u ⬝ᵥ pairedOddNoise eplus eminus i =
      ((u ⬝ᵥ eplus i) - (u ⬝ᵥ eminus i))/2 := by
  simp [pairedOddNoise, dotProduct, Fin.sum_univ_three]
  ring

theorem paired_even_noise_dot (eplus eminus : Fin 6 → Vector3)
    (i : Fin 6) (u : Vector3) :
    u ⬝ᵥ pairedEvenNoise eplus eminus i =
      ((u ⬝ᵥ eplus i) + (u ⬝ᵥ eminus i))/2 := by
  simp [pairedEvenNoise, dotProduct, Fin.sum_univ_three]
  ring

private theorem pair_half_difference_second_moment
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (a b c d : Ω → ℝ) :
    icoExpectation p (fun ω => ((a ω - b ω)/2) * ((c ω - d ω)/2)) =
      (icoExpectation p (fun ω => a ω * c ω) -
       icoExpectation p (fun ω => a ω * d ω) -
       icoExpectation p (fun ω => b ω * c ω) +
       icoExpectation p (fun ω => b ω * d ω))/4 := by
  simp only [icoExpectation, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

private theorem pair_half_sum_second_moment
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (a b c d : Ω → ℝ) :
    icoExpectation p (fun ω => ((a ω + b ω)/2) * ((c ω + d ω)/2)) =
      (icoExpectation p (fun ω => a ω * c ω) +
       icoExpectation p (fun ω => a ω * d ω) +
       icoExpectation p (fun ω => b ω * c ω) +
       icoExpectation p (fun ω => b ω * d ω))/4 := by
  simp only [icoExpectation, ← Finset.sum_add_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

private theorem pair_half_difference_sum_second_moment
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (a b c d : Ω → ℝ) :
    icoExpectation p (fun ω => ((a ω - b ω)/2) * ((c ω + d ω)/2)) =
      (icoExpectation p (fun ω => a ω * c ω) +
       icoExpectation p (fun ω => a ω * d ω) -
       icoExpectation p (fun ω => b ω * c ω) -
       icoExpectation p (fun ω => b ω * d ω))/4 := by
  simp only [icoExpectation, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

private theorem pair_half_difference_mean
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (a b : Ω → ℝ) :
    icoExpectation p (fun ω => (a ω - b ω)/2) =
      (icoExpectation p a - icoExpectation p b)/2 := by
  simp only [icoExpectation, ← Finset.sum_sub_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

private theorem pair_half_sum_mean
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (a b : Ω → ℝ) :
    icoExpectation p (fun ω => (a ω + b ω)/2) =
      (icoExpectation p a + icoExpectation p b)/2 := by
  simp only [icoExpectation, ← Finset.sum_add_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

/-- Equal isotropic tangent second moments for the two orientations, with
zero plus/minus cross moments. The latter is the exact second-moment
consequence of independent centered plus and minus errors used here. -/
def PairedTangentCovariance {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (sigmaSq : ℝ) : Prop :=
  IcoTangentCovariance p eplus sigmaSq ∧
  IcoTangentCovariance p eminus sigmaSq ∧
  ∀ (i j : Fin 6) (u v : Vector3),
    icoExpectation p (fun ω =>
      (u ⬝ᵥ eplus ω i) * (v ⬝ᵥ eminus ω j)) = 0

/-- Centering is stated separately from the second-moment table so that the
mathematical covariance, rather than merely its raw second moment, is exact. -/
def PairedCentered {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3) : Prop :=
  (∀ i u, icoExpectation p (fun ω => u ⬝ᵥ eplus ω i) = 0) ∧
  (∀ i u, icoExpectation p (fun ω => u ⬝ᵥ eminus ω i) = 0)

theorem paired_odd_mean_zero
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (hcenter : PairedCentered p eplus eminus)
    (i : Fin 6) (u : Vector3) :
    icoExpectation p (fun ω =>
      u ⬝ᵥ pairedOddNoise (eplus ω) (eminus ω) i) = 0 := by
  simp_rw [paired_odd_noise_dot]
  rw [pair_half_difference_mean, hcenter.1 i u, hcenter.2 i u]
  ring

theorem paired_even_mean_zero
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (hcenter : PairedCentered p eplus eminus)
    (i : Fin 6) (u : Vector3) :
    icoExpectation p (fun ω =>
      u ⬝ᵥ pairedEvenNoise (eplus ω) (eminus ω) i) = 0 := by
  simp_rw [paired_even_noise_dot]
  rw [pair_half_sum_mean, hcenter.1 i u, hcenter.2 i u]
  ring

theorem paired_reverse_cross_moment_zero
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (sigmaSq : ℝ)
    (hcov : PairedTangentCovariance p eplus eminus sigmaSq)
    (i j : Fin 6) (u v : Vector3) :
    icoExpectation p (fun ω =>
      (u ⬝ᵥ eminus ω i) * (v ⬝ᵥ eplus ω j)) = 0 := by
  have h := hcov.2.2 j i v u
  calc
    icoExpectation p (fun ω =>
      (u ⬝ᵥ eminus ω i) * (v ⬝ᵥ eplus ω j)) =
        icoExpectation p (fun ω =>
          (v ⬝ᵥ eplus ω j) * (u ⬝ᵥ eminus ω i)) := by
            unfold icoExpectation
            apply Finset.sum_congr rfl
            intro ω hω
            ring
    _ = 0 := h

theorem paired_odd_tangent_covariance
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (sigmaSq : ℝ)
    (hcov : PairedTangentCovariance p eplus eminus sigmaSq) :
    IcoTangentCovariance p
      (fun ω i => pairedOddNoise (eplus ω) (eminus ω) i)
      (sigmaSq/2) := by
  intro i j u v
  simp_rw [paired_odd_noise_dot]
  rw [pair_half_difference_second_moment]
  rw [hcov.1 i j u v, hcov.2.1 i j u v,
    hcov.2.2 i j u v,
    paired_reverse_cross_moment_zero p eplus eminus sigmaSq hcov i j u v]
  split_ifs <;> ring

theorem paired_even_tangent_covariance
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (sigmaSq : ℝ)
    (hcov : PairedTangentCovariance p eplus eminus sigmaSq) :
    IcoTangentCovariance p
      (fun ω i => pairedEvenNoise (eplus ω) (eminus ω) i)
      (sigmaSq/2) := by
  intro i j u v
  simp_rw [paired_even_noise_dot]
  rw [pair_half_sum_second_moment]
  rw [hcov.1 i j u v, hcov.2.1 i j u v,
    hcov.2.2 i j u v,
    paired_reverse_cross_moment_zero p eplus eminus sigmaSq hcov i j u v]
  split_ifs <;> ring

/-- Odd and even estimation channels are uncorrelated under the paired
equal-covariance and zero-cross-moment model. -/
theorem paired_odd_even_cross_moment_zero
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (sigmaSq : ℝ)
    (hcov : PairedTangentCovariance p eplus eminus sigmaSq)
    (i j : Fin 6) (u v : Vector3) :
    icoExpectation p (fun ω =>
      (u ⬝ᵥ pairedOddNoise (eplus ω) (eminus ω) i) *
      (v ⬝ᵥ pairedEvenNoise (eplus ω) (eminus ω) j)) = 0 := by
  simp_rw [paired_odd_noise_dot, paired_even_noise_dot]
  rw [pair_half_difference_sum_second_moment]
  rw [hcov.1 i j u v, hcov.2.1 i j u v,
    hcov.2.2 i j u v,
    paired_reverse_cross_moment_zero p eplus eminus sigmaSq hcov i j u v]
  split_ifs <;> ring

/-- The odd noise passed through the source's six-plane tensor inverse has
exactly half the single-orientation covariance. -/
theorem paired_odd_tensor_covariance
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (htanplus : ∀ ω i, icoAxis i ⬝ᵥ eplus ω i = 0)
    (htanminus : ∀ ω i, icoAxis i ⬝ᵥ eminus ω i = 0)
    (sigmaSq : ℝ)
    (hcov : PairedTangentCovariance p eplus eminus sigmaSq)
    (Q R : stfSubspace) :
    let eodd := fun ω i => pairedOddNoise (eplus ω) (eminus ω) i
    let heodd : ∀ ω i, icoAxis i ⬝ᵥ eodd ω i = 0 :=
      fun ω i => paired_odd_noise_tangent (eplus ω) (eminus ω)
        (htanplus ω) (htanminus ω) i
    icoExpectation p (fun ω =>
      ((Q.val * (icoNoiseTensor (eodd ω) (heodd ω)).val).trace) *
      ((R.val * (icoNoiseTensor (eodd ω) (heodd ω)).val).trace)) =
      (5/12:ℝ) * sigmaSq * (Q.val * R.val).trace := by
  dsimp
  rw [ico_noise_tensor_covariance p
    (fun ω i => pairedOddNoise (eplus ω) (eminus ω) i)
    (fun ω i => paired_odd_noise_tangent (eplus ω) (eminus ω)
      (htanplus ω) (htanminus ω) i)
    (sigmaSq/2) (paired_odd_tangent_covariance p eplus eminus sigmaSq hcov)
    Q R]
  ring

theorem paired_odd_tensor_mean_zero
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (htanplus : ∀ ω i, icoAxis i ⬝ᵥ eplus ω i = 0)
    (htanminus : ∀ ω i, icoAxis i ⬝ᵥ eminus ω i = 0)
    (hcenter : PairedCentered p eplus eminus)
    (R : stfSubspace) :
    let eodd := fun ω i => pairedOddNoise (eplus ω) (eminus ω) i
    let heodd : ∀ ω i, icoAxis i ⬝ᵥ eodd ω i = 0 :=
      fun ω i => paired_odd_noise_tangent (eplus ω) (eminus ω)
        (htanplus ω) (htanminus ω) i
    icoExpectation p (fun ω =>
      (R.val * (icoNoiseTensor (eodd ω) (heodd ω)).val).trace) = 0 := by
  dsimp
  exact ico_noise_tensor_mean_zero p
    (fun ω i => pairedOddNoise (eplus ω) (eminus ω) i)
    (fun ω i => paired_odd_noise_tangent (eplus ω) (eminus ω)
      (htanplus ω) (htanminus ω) i)
    (paired_odd_mean_zero p eplus eminus hcenter) R

theorem plane_projection_pair_idempotent (n u v : Vector3)
    (hunit : n ⬝ᵥ n = 1) :
    (planeProjection n u) ⬝ᵥ (planeProjection n v) =
      u ⬝ᵥ planeProjection n v := by
  simp [planeProjection, dotProduct_sub, dotProduct_smul,
    sub_dotProduct, smul_dotProduct, hunit,
    dotProduct_comm n u, dotProduct_comm n v]
  ring

theorem ico_six_projection_pair_sum (u v : Vector3) :
    (∑ i : Fin 6,
      (planeProjection (icoAxis i) u) ⬝ᵥ
        (planeProjection (icoAxis i) v)) =
      4 * (u ⬝ᵥ v) := by
  calc
    _ = ∑ i : Fin 6, u ⬝ᵥ planeProjection (icoAxis i) v := by
      apply Finset.sum_congr rfl
      intro i hi
      exact plane_projection_pair_idempotent _ u v (ico_axis_unit i)
    _ = u ⬝ᵥ (∑ i : Fin 6, planeProjection (icoAxis i) v) := by
      rw [dotProduct_sum]
    _ = 4 * (u ⬝ᵥ v) := by
      rw [ico_six_plane_projection_sum]
      simp [dotProduct_smul]

/-- Error in the six-plane normal-equation inverse for the common rotation. -/
noncomputable def icoEvenRotationNoise
    (e : Fin 6 → Vector3) (b : ℝ) : Vector3 :=
  (1/(4*b):ℝ) • ∑ i : Fin 6, e i

theorem ico_even_rotation_noise_dot
    (e : Fin 6 → Vector3) (b : ℝ) (u : Vector3) :
    u ⬝ᵥ icoEvenRotationNoise e b =
      (1/(4*b):ℝ) * ∑ i : Fin 6, u ⬝ᵥ e i := by
  simp [icoEvenRotationNoise, dotProduct_smul, dotProduct_sum]

theorem ico_six_tangent_sum_covariance
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Fin 6 → Vector3)
    (sigmaSq : ℝ) (hcov : IcoTangentCovariance p e sigmaSq)
    (u v : Vector3) :
    icoExpectation p (fun ω =>
      (∑ i : Fin 6, u ⬝ᵥ e ω i) *
      (∑ j : Fin 6, v ⬝ᵥ e ω j)) =
      4 * sigmaSq * (u ⬝ᵥ v) := by
  rw [ico_weighted_sum_product]
  have hterm (i j : Fin 6) :
      icoExpectation p (fun ω =>
        (u ⬝ᵥ e ω i) * (v ⬝ᵥ e ω j)) =
        if i = j then
          sigmaSq * (planeProjection (icoAxis i) u ⬝ᵥ
            planeProjection (icoAxis j) v)
        else 0 := hcov i j u v
  simp_rw [hterm]
  simp [← Finset.mul_sum, ico_six_projection_pair_sum]
  ring

/-- The printed omega covariance factor under the explicit paired-error
second-moment contract. This is a coordinate-free bilinear identity and hence
`sigmaSq/(8*b²) I₃` in any orthonormal vector frame. -/
theorem paired_even_rotation_covariance
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (sigmaSq b : ℝ) (hb : b ≠ 0)
    (hcov : PairedTangentCovariance p eplus eminus sigmaSq)
    (u v : Vector3) :
    icoExpectation p (fun ω =>
      (u ⬝ᵥ icoEvenRotationNoise
        (pairedEvenNoise (eplus ω) (eminus ω)) b) *
      (v ⬝ᵥ icoEvenRotationNoise
        (pairedEvenNoise (eplus ω) (eminus ω)) b)) =
      (sigmaSq/(8*b^2)) * (u ⬝ᵥ v) := by
  simp_rw [ico_even_rotation_noise_dot]
  have hscale :
      icoExpectation p (fun ω =>
        ((1/(4*b):ℝ) *
          (∑ i : Fin 6,
            u ⬝ᵥ pairedEvenNoise (eplus ω) (eminus ω) i)) *
        ((1/(4*b):ℝ) *
          (∑ j : Fin 6,
            v ⬝ᵥ pairedEvenNoise (eplus ω) (eminus ω) j))) =
      (1/(4*b):ℝ)^2 *
        icoExpectation p (fun ω =>
          (∑ i : Fin 6,
            u ⬝ᵥ pairedEvenNoise (eplus ω) (eminus ω) i) *
          (∑ j : Fin 6,
            v ⬝ᵥ pairedEvenNoise (eplus ω) (eminus ω) j)) := by
    unfold icoExpectation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω hω
    ring
  rw [hscale, ico_six_tangent_sum_covariance p
    (fun ω i => pairedEvenNoise (eplus ω) (eminus ω) i)
    (sigmaSq/2)
    (paired_even_tangent_covariance p eplus eminus sigmaSq hcov) u v]
  field_simp
  ring

theorem paired_even_rotation_mean_zero
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (eplus eminus : Ω → Fin 6 → Vector3)
    (hcenter : PairedCentered p eplus eminus)
    (b : ℝ) (u : Vector3) :
    icoExpectation p (fun ω =>
      u ⬝ᵥ icoEvenRotationNoise
        (pairedEvenNoise (eplus ω) (eminus ω)) b) = 0 := by
  simp_rw [ico_even_rotation_noise_dot]
  unfold icoExpectation
  calc
    (∑ ω, p ω *
      ((1/(4*b):ℝ) *
        ∑ i : Fin 6, u ⬝ᵥ pairedEvenNoise (eplus ω) (eminus ω) i)) =
        (1/(4*b):ℝ) *
          ∑ i : Fin 6,
            icoExpectation p (fun ω =>
              u ⬝ᵥ pairedEvenNoise (eplus ω) (eminus ω) i) := by
                simp only [icoExpectation, Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro i hi
                apply Finset.sum_congr rfl
                intro ω hω
                ring
    _ = 0 := by
      simp [paired_even_mean_zero p eplus eminus hcenter]

/-- Applying the printed six-plane STF inverse to the odd noisy paired data
returns the true tensor plus the precise odd-noise reconstruction error. -/
theorem paired_odd_noisy_tensor_inverse
    (Q : stfSubspace) (w : Vector3) (b : ℝ)
    (eplus eminus : Fin 6 → Vector3)
    (hplus : ∀ i, icoAxis i ⬝ᵥ eplus i = 0)
    (hminus : ∀ i, icoAxis i ⬝ᵥ eminus i = 0) :
    (5/6:ℝ) •
      (∑ i : Fin 6,
        planeSymOuter
          ((1/2:ℝ) •
            (pairedPositiveNoisy Q w (icoAxis i) (eplus i) b -
             pairedNegativeNoisy Q w (icoAxis i) (eminus i) b))
          (icoAxis i)) =
      Q.val +
        (icoNoiseTensor (pairedOddNoise eplus eminus)
          (paired_odd_noise_tangent eplus eminus hplus hminus)).val := by
  simp_rw [paired_odd_noisy_readout]
  exact ico_noisy_reconstruction Q
    (pairedOddNoise eplus eminus)
    (paired_odd_noise_tangent eplus eminus hplus hminus)

/-- Applying the common-rotation normal equations to the even noisy paired
data returns the true rotation plus its explicit six-axis noise term. -/
theorem paired_even_noisy_rotation_inverse
    (Q : stfSubspace) (w : Vector3) (b : ℝ) (hb : b ≠ 0)
    (eplus eminus : Fin 6 → Vector3) :
    (1/(4*b):ℝ) •
      (∑ i : Fin 6,
        (1/2:ℝ) •
          (pairedPositiveNoisy Q w (icoAxis i) (eplus i) b +
           pairedNegativeNoisy Q w (icoAxis i) (eminus i) b)) =
      w + icoEvenRotationNoise (pairedEvenNoise eplus eminus) b := by
  simp_rw [paired_even_noisy_readout]
  rw [Finset.sum_add_distrib, smul_add,
    ico_six_even_rotation_inverse w b hb]
  rfl

end Continuance.OrbitalQuadrupole
