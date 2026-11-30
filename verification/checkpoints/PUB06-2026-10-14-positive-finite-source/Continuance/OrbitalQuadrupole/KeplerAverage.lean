import Continuance.OrbitalQuadrupole.OrbitAverage
import Continuance.OrbitalQuadrupole.AveragedHamiltonian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# PUB06: Kepler weighting and orbital-frame assembly

The source radius, period and angular momentum give exactly the time
weight used by the angular-moment calculation. The time average is
written in true anomaly with the explicit areal-law Jacobian r²/h.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MeasureTheory

/-- Rows of an orthonormal orbital frame: two in-plane directions and normal. -/
def orbitalFrame (u v n : Vector3) : Tensor3 := ![u, v, n]

/-- Orthogonality supplies the complete frame identity, not an extra
independent assumption about outer products. -/
theorem orthonormal_orbital_frame_identity (u v n : Vector3)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (huv : u ⬝ᵥ v = 0) (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0) :
    vecMulVec u u + vecMulVec v v = (1 : Tensor3) - vecMulVec n n := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
  have hnu : n ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hun
  have hnv : n ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hvn
  have hrows : orbitalFrame u v n * (orbitalFrame u v n).transpose = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hu hv hn huv hun hvn hvu hnu hnv
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [orbitalFrame, Matrix.transpose, Fin.sum_univ_three,
        hu, hv, hn, huv, hun, hvn, hvu, hnu, hnv]
  have hcolumns := mul_eq_one_comm.mp hrows
  ext i j
  have hentry := congrArg (fun M : Tensor3 => M i j) hcolumns
  rw [Matrix.mul_apply] at hentry
  simpa [orbitalFrame, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.transpose, Matrix.vecMulVec, Matrix.one_apply,
    eq_sub_iff_add_eq, add_assoc] using hentry

/-- Source Kepler radius as a function of true anomaly. -/
noncomputable def orbitRadius (a e f : ℝ) : ℝ :=
  a * (1 - e ^ 2) / (1 + e * Real.cos f)

/-- Kepler period in the source's fixed positive-mass monopole model. -/
noncomputable def orbitPeriod (mu a : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (a ^ 3 / mu)

theorem orbit_radius_positive (a e f : ℝ)
    (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    0 < orbitRadius a e f := by
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  have hd : 0 < 1 + e * Real.cos f := by
    nlinarith [Real.neg_one_le_cos f]
  exact div_pos (mul_pos ha hx) hd

theorem orbit_period_positive (mu a : ℝ) (hmu : 0 < mu) (ha : 0 < a) :
    0 < orbitPeriod mu a := by
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.sqrt_pos.2 (div_pos (pow_pos ha 3) hmu))

theorem positive_three_halves_power (x : ℝ) (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- The dimensional constants in the areal-law time weight cancel
exactly to the source's averaged coefficient. -/
theorem orbit_period_momentum_product (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    orbitPeriod mu a * orbitMomentum mu a e =
      2 * Real.pi * a ^ 2 * Real.sqrt (1 - e ^ 2) := by
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  have hrad : (a ^ 3 / mu) * (mu * a * (1 - e ^ 2)) =
      (a ^ 2) ^ 2 * (1 - e ^ 2) := by
    field_simp
  rw [orbitPeriod, orbitMomentum, mul_assoc,
    ← Real.sqrt_mul (div_nonneg (pow_nonneg ha.le 3) hmu.le), hrad,
    Real.sqrt_mul (sq_nonneg (a ^ 2)), Real.sqrt_sq (sq_nonneg a)]
  ring

theorem orbit_time_weight_denominator (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    orbitPeriod mu a * orbitMomentum mu a e * a * (1 - e ^ 2) =
      2 * Real.pi * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ) := by
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  rw [orbit_period_momentum_product mu a e hmu ha he0 he1,
    positive_three_halves_power _ hx]
  ring

/-- At fixed monopole parameter and semimajor axis, C h³ is independent
of eccentricity. This justifies holding that coefficient fixed when
differentiating the averaged energy in angular-momentum coordinates. -/
theorem orbit_scale_momentum_cube (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    orbitScale a e * orbitMomentum mu a e ^ 3 =
      3 * Real.sqrt (mu * a) ^ 3 / (4 * a ^ 3) := by
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  have hcube : Real.sqrt (1 - e ^ 2) ^ 3 =
      (1 - e ^ 2) * Real.sqrt (1 - e ^ 2) := by
    calc
      _ = Real.sqrt (1 - e ^ 2) ^ 2 * Real.sqrt (1 - e ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt hx.le]
  rw [orbitScale, orbitMomentum, Real.sqrt_mul (mul_nonneg hmu.le ha.le),
    mul_pow, hcube, positive_three_halves_power _ hx]
  field_simp

/-- The time Jacobian times the radial inverse-cube factor. -/
theorem orbit_radial_time_weight (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    (1 / orbitRadius a e f ^ 3) *
      (orbitRadius a e f ^ 2 / orbitMomentum mu a e) / orbitPeriod mu a =
      (1 + e * Real.cos f) /
        (2 * Real.pi * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ)) := by
  have hr := (orbit_radius_positive a e f ha he0 he1).ne'
  have hh := (orbit_constants_positive mu a e hmu ha he0 he1).1.ne'
  have hT := (orbit_period_positive mu a hmu ha).ne'
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  have hd : 0 < 1 + e * Real.cos f := by
    nlinarith [Real.neg_one_le_cos f]
  have hden := orbit_time_weight_denominator mu a e hmu ha he0 he1
  calc
    _ = 1 / (orbitPeriod mu a * orbitMomentum mu a e * orbitRadius a e f) := by
      field_simp
    _ = (1 + e * Real.cos f) /
        (orbitPeriod mu a * orbitMomentum mu a e * a * (1 - e ^ 2)) := by
      unfold orbitRadius
      field_simp
    _ = _ := by rw [hden]

/-- The leading Kepler time-weighted tensor, expressed using true anomaly.
The explicit Jacobian r²/h is the adopted areal-law parameterization. -/
noncomputable def keplerWeightedMoment (u v : Vector3) (mu a e : ℝ) : Tensor3 :=
  fun i j => (∫ f in (0 : ℝ)..(2 * Real.pi),
    radialDirection u v f i * radialDirection u v f j *
      ((1 / orbitRadius a e f ^ 3) *
        (orbitRadius a e f ^ 2 / orbitMomentum mu a e) / orbitPeriod mu a))

/-- The actual radius/period/Jacobian integrand reduces to the exact
angular-moment expression proved in OrbitAverage. -/
theorem kepler_weighted_moment_eq_true_anomaly (u v : Vector3) (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    keplerWeightedMoment u v mu a e = trueAnomalyMoment u v a e := by
  ext i j
  unfold keplerWeightedMoment trueAnomalyMoment
  simp_rw [orbit_radial_time_weight mu a e _ hmu ha he0 he1]
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro f _
  ring

/-- The printed tensor average now follows from the areal-law Kepler
weight and ordinary orthonormality, with no outer-product hypothesis. -/
theorem kepler_weighted_moment_entry (u v n : Vector3) (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (huv : u ⬝ᵥ v = 0) (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0)
    (i j : Fin 3) :
    keplerWeightedMoment u v mu a e i j =
      ((if i = j then 1 else 0) - n i * n j) /
        (2 * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ)) := by
  rw [kepler_weighted_moment_eq_true_anomaly u v mu a e hmu ha he0 he1]
  exact true_anomaly_moment_entry u v n a e
    (orthonormal_orbital_frame_identity u v n hu hv hn huv hun hvn) i j

/-- Change of variables to an actual time integral. The clock and its
areal-law derivative/endpoints are explicit hypotheses, not inferred from
the name of the weighted integral. -/
theorem kepler_time_average_of_clock (u v : Vector3) (mu a e : ℝ)
    (time density : ℝ → ℝ) (_hmu : 0 < mu) (_ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1)
    (hclock : ∀ f ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt time (orbitRadius a e f ^ 2 / orbitMomentum mu a e) f)
    (hstart : time 0 = 0) (hend : time (2 * Real.pi) = orbitPeriod mu a)
    (hcont : Continuous density) (i j : Fin 3)
    (hdensity : ∀ f ∈ Set.uIcc 0 (2 * Real.pi),
      density (time f) = radialDirection u v f i * radialDirection u v f j /
        orbitRadius a e f ^ 3) :
    (∫ t in (0 : ℝ)..orbitPeriod mu a, density t) / orbitPeriod mu a =
      keplerWeightedMoment u v mu a e i j := by
  have hrad : Continuous (orbitRadius a e) := by
    unfold orbitRadius
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro f
    have hp : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
    exact hp.ne'
  have hweight : Continuous (fun f => orbitRadius a e f ^ 2 / orbitMomentum mu a e) := by
    exact (hrad.pow 2).div_const _
  have hsub := intervalIntegral.integral_comp_mul_deriv hclock hweight.continuousOn hcont
  rw [hstart, hend] at hsub
  rw [← hsub, ← intervalIntegral.integral_div]
  unfold keplerWeightedMoment
  apply intervalIntegral.integral_congr
  intro f hf
  simp only [Function.comp_apply]
  rw [hdensity f hf]
  ring

/-- The quadrupole part of the averaged potential as a contraction with
the exactly evaluated Kepler-weighted radial tensor. -/
noncomputable def meanQuadrupolePotential (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) : ℝ :=
  -(3 : ℝ) / 2 * ∑ i : Fin 3, ∑ j : Fin 3,
    Q i j * keplerWeightedMoment u v mu a e i j

/-- The source's averaged Hamiltonian C nᵀQn follows from the evaluated
moment and trace freedom, including its sign and normalization. -/
theorem mean_quadrupole_potential_eq (Q : Tensor3) (u v n : Vector3) (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (htrace : Q.trace = 0)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (huv : u ⬝ᵥ v = 0) (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0) :
    meanQuadrupolePotential Q u v mu a e = orbitScale a e * apsidalReadout Q n := by
  have hlast : Q 2 2 = -Q 0 0 - Q 1 1 := by
    simp only [Matrix.trace_fin_three] at htrace
    linarith
  unfold meanQuadrupolePotential
  simp only [Fin.sum_univ_three]
  simp only [kepler_weighted_moment_entry u v n mu a e hmu ha he0 he1
    hu hv hn huv hun hvn]
  simp [orbitScale, apsidalReadout, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, hlast]
  field_simp
  ring

/-- The literal quadrupole-potential integral with the areal-law time weight. -/
noncomputable def meanPotentialIntegral (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) : ℝ :=
  ∫ f in (0 : ℝ)..(2 * Real.pi),
    (-(3 : ℝ) / 2) *
      (radialDirection u v f ⬝ᵥ (Q *ᵥ radialDirection u v f)) *
      ((1 / orbitRadius a e f ^ 3) *
        (orbitRadius a e f ^ 2 / orbitMomentum mu a e) / orbitPeriod mu a)

/-- Finite contraction commutes with the integral. Thus the tensor
calculation is bound to the literal potential average, not only to an
algebraically named Hamiltonian. -/
theorem mean_potential_integral_eq_contraction (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    meanPotentialIntegral Q u v mu a e = meanQuadrupolePotential Q u v mu a e := by
  let W : ℝ → ℝ := fun f => (1 / orbitRadius a e f ^ 3) *
    (orbitRadius a e f ^ 2 / orbitMomentum mu a e) / orbitPeriod mu a
  have hW : Continuous W := by
    dsimp [W]
    simp_rw [orbit_radial_time_weight mu a e _ hmu ha he0 he1]
    fun_prop
  have hint (i j : Fin 3) : IntervalIntegrable
      (fun f => Q i j * (radialDirection u v f i * radialDirection u v f j * W f))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold radialDirection
    fun_prop
  have hrow (i : Fin 3) : IntervalIntegrable
      (fun f => ∑ j : Fin 3,
        Q i j * (radialDirection u v f i * radialDirection u v f j * W f))
      volume 0 (2 * Real.pi) := by
    exact IntervalIntegrable.sum Finset.univ (fun j _ => hint i j)
  have hquad (f : ℝ) :
      (radialDirection u v f ⬝ᵥ (Q *ᵥ radialDirection u v f)) * W f =
        ∑ i : Fin 3, ∑ j : Fin 3,
          Q i j * (radialDirection u v f i * radialDirection u v f j * W f) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  unfold meanPotentialIntegral meanQuadrupolePotential keplerWeightedMoment
  change (∫ f in (0 : ℝ)..(2 * Real.pi),
    (-(3 : ℝ) / 2) * (radialDirection u v f ⬝ᵥ (Q *ᵥ radialDirection u v f)) * W f) = _
  have hfun : (fun f => (-(3 : ℝ) / 2) *
      (radialDirection u v f ⬝ᵥ (Q *ᵥ radialDirection u v f)) * W f) =
      (fun f => (-(3 : ℝ) / 2) * ∑ i : Fin 3, ∑ j : Fin 3,
        Q i j * (radialDirection u v f i * radialDirection u v f j * W f)) := by
    funext f
    rw [← hquad f]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hrow i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact intervalIntegral.integral_const_mul _ _

/-- The literal leading Kepler potential average is C nᵀQn. -/
theorem mean_potential_integral_eq (Q : Tensor3) (u v n : Vector3) (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (htrace : Q.trace = 0)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (huv : u ⬝ᵥ v = 0) (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0) :
    meanPotentialIntegral Q u v mu a e = orbitScale a e * apsidalReadout Q n := by
  rw [mean_potential_integral_eq_contraction Q u v mu a e hmu ha he0 he1]
  exact mean_quadrupole_potential_eq Q u v n mu a e hmu ha he0 he1
    htrace hu hv hn huv hun hvn

/-- The earlier analytic gradient is now bound to the coefficient fixed
by the actual source Kepler constants at fixed mu and a. -/
theorem kepler_energy_directional_derivative (Q : Tensor3) (n d : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hn : n ⬝ᵥ n = 1) (hsym : Q.transpose = Q) :
    HasDerivAt
      (fun t => momentumEnergy Q (momentumPath n d (orbitMomentum mu a e) t)
        (3 * Real.sqrt (mu * a) ^ 3 / (4 * a ^ 3)))
      (modelRotationGenerator Q n (orbitMomentum mu a e) (orbitScale a e) ⬝ᵥ d) 0 := by
  rw [← orbit_scale_momentum_cube mu a e hmu ha he0 he1]
  exact momentum_energy_directional_derivative Q n d (orbitMomentum mu a e)
    (orbitScale a e) (orbit_constants_positive mu a e hmu ha he0 he1).1 hn hsym

end Continuance.OrbitalQuadrupole
