import Continuance.TidalReconstruction.SphericalFamily

/-!
# Coordinate metric for PUB03 Proposition 6.2

The manuscript's local Lorentzian metric is written with time index `none`
and spatial indices `some i`. The curvature sign will be fixed explicitly
when the coordinate connection is introduced.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

abbrev LocalCoordinate (dimension : ℕ) := Option (Fin dimension) → ℝ

/-- The central timelike coordinate line. -/
def centralCoordinate (time : ℝ) : LocalCoordinate dimension :=
  fun index => match index with
    | none => time
    | some _ => 0

/-- Variation in exactly one spacetime coordinate. -/
def coordinateShift (point : LocalCoordinate dimension)
    (axis : Option (Fin dimension)) (offset : ℝ) :
    LocalCoordinate dimension :=
  fun index => point index + if index = axis then offset else 0

/-- Partial derivative in the named coordinate direction. -/
noncomputable def coordinatePartial
    (function : LocalCoordinate dimension → ℝ)
    (axis : Option (Fin dimension))
    (point : LocalCoordinate dimension) : ℝ :=
  deriv (fun offset => function (coordinateShift point axis offset)) 0

/-- Spatial quadratic form in the time-dependent symmetric tide. -/
def localMetricQuadratic
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) : ℝ :=
  ∑ row : Fin dimension, ∑ column : Fin dimension,
    point (some row) * tide (point none) row column * point (some column)

/-- The lapse-square coefficient `1 + xᵀT(t)x`. -/
def localMetricLapse
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) : ℝ :=
  1 + localMetricQuadratic tide point

/-- The displayed block-diagonal coordinate metric. -/
def localMetric
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) :
    Matrix (Option (Fin dimension)) (Option (Fin dimension)) ℝ :=
  fun first second => match first, second with
    | none, none => -localMetricLapse tide point
    | some i, some j => if i = j then 1 else 0
    | _, _ => 0

theorem local_metric_lapse_central
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) :
    localMetricLapse tide (centralCoordinate time) = 1 := by
  simp [localMetricLapse, localMetricQuadratic, centralCoordinate]

theorem local_metric_central_time
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) :
    localMetric tide (centralCoordinate time) none none = -1 := by
  simp [localMetric, local_metric_lapse_central]

theorem local_metric_central_spatial
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (i j : Fin dimension) :
    localMetric tide (centralCoordinate time) (some i) (some j) =
      if i = j then 1 else 0 := rfl

/-- The metric has one negative time square and Euclidean spatial block
where the lapse coefficient is positive. -/
theorem local_metric_diagonal_quadratic
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point velocity : LocalCoordinate dimension) :
    (∑ first : Option (Fin dimension), ∑ second : Option (Fin dimension),
      velocity first * localMetric tide point first second * velocity second) =
      -localMetricLapse tide point * velocity none ^ 2 +
        ∑ row : Fin dimension, velocity (some row) ^ 2 := by
  simp [Fintype.sum_option, localMetric, pow_two, mul_assoc, mul_comm, mul_left_comm]

theorem coordinate_shift_central_time (time offset : ℝ) :
    coordinateShift (centralCoordinate (dimension := dimension) time) none offset =
      centralCoordinate (time + offset) := by
  funext index
  cases index with
  | none => simp [coordinateShift, centralCoordinate]
  | some i => simp [coordinateShift, centralCoordinate]

theorem local_metric_lapse_time_partial_central
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) :
    coordinatePartial (localMetricLapse tide) none
      (centralCoordinate time) = 0 := by
  simp only [coordinatePartial, coordinate_shift_central_time]
  have h : (fun offset : ℝ =>
      localMetricLapse tide (centralCoordinate (time + offset))) =
      fun _ => (1 : ℝ) := by
    funext offset
    exact local_metric_lapse_central tide (time + offset)
  rw [h]
  simp

theorem coordinate_shift_central_spatial_time
    (time offset : ℝ) (axis : Fin dimension) :
    (coordinateShift (centralCoordinate time) (some axis) offset) none = time := by
  simp [coordinateShift, centralCoordinate]

theorem coordinate_shift_central_spatial_entry
    (time offset : ℝ) (axis row : Fin dimension) :
    (coordinateShift (centralCoordinate time) (some axis) offset) (some row) =
      if row = axis then offset else 0 := by
  simp [coordinateShift, centralCoordinate, eq_comm]

theorem local_metric_quadratic_spatial_ray
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time offset : ℝ) (axis : Fin dimension) :
    localMetricQuadratic tide
      (coordinateShift (centralCoordinate time) (some axis) offset) =
      offset ^ 2 * tide time axis axis := by
  simp [localMetricQuadratic, coordinate_shift_central_spatial_time,
    coordinate_shift_central_spatial_entry]
  ring

theorem local_metric_lapse_spatial_partial_central
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (axis : Fin dimension) :
    coordinatePartial (localMetricLapse tide) (some axis)
      (centralCoordinate time) = 0 := by
  simp only [coordinatePartial, localMetricLapse,
    local_metric_quadratic_spatial_ray]
  have h : HasDerivAt
      (fun offset : ℝ => 1 + offset ^ 2 * tide time axis axis) 0 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      (tide time axis axis)).const_add 1 using 1 <;> simp
  exact h.deriv

/-- The inverse metric is defined on the region with nonzero lapse square. -/
noncomputable def localInverseMetric
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) :
    Matrix (Option (Fin dimension)) (Option (Fin dimension)) ℝ :=
  fun first second => match first, second with
    | none, none => -(localMetricLapse tide point)⁻¹
    | some i, some j => if i = j then 1 else 0
    | _, _ => 0

theorem local_metric_inverse_mul
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension)
    (nonzero : localMetricLapse tide point ≠ 0) :
    localInverseMetric tide point * localMetric tide point = 1 := by
  ext first second
  cases first with
  | none =>
    cases second with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, localInverseMetric,
        localMetric, nonzero]
    | some j =>
      simp [Matrix.mul_apply, Fintype.sum_option, localInverseMetric,
        localMetric]
  | some i =>
    cases second with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, localInverseMetric,
        localMetric]
    | some j =>
      simp [Matrix.mul_apply, Fintype.sum_option, localInverseMetric,
        localMetric, Matrix.one_apply]

theorem local_metric_inverse_central
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) :
    localInverseMetric tide (centralCoordinate time) *
      localMetric tide (centralCoordinate time) = 1 := by
  apply local_metric_inverse_mul
  rw [local_metric_lapse_central]
  norm_num

theorem local_metric_lapse_continuousAt_central
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (htide : ContinuousAt tide time) :
    ContinuousAt (localMetricLapse tide) (centralCoordinate time) := by
  have htime : ContinuousAt (fun point : LocalCoordinate dimension => point none)
      (centralCoordinate time) := (continuous_apply none).continuousAt
  have hT : ContinuousAt (fun point : LocalCoordinate dimension => tide (point none))
      (centralCoordinate time) := by
    change ContinuousAt (tide ∘ fun point : LocalCoordinate dimension => point none)
      (centralCoordinate time)
    exact htide.comp (by simpa [centralCoordinate] using htime)
  have hterm (row column : Fin dimension) : ContinuousAt
      (fun point : LocalCoordinate dimension =>
        point (some row) * tide (point none) row column * point (some column))
      (centralCoordinate time) := by
    have hrow : ContinuousAt (fun point : LocalCoordinate dimension => point (some row))
        (centralCoordinate time) := (continuous_apply (some row)).continuousAt
    have hcolumn : ContinuousAt
        (fun point : LocalCoordinate dimension => point (some column))
        (centralCoordinate time) := (continuous_apply (some column)).continuousAt
    have hentry : ContinuousAt
        (fun point : LocalCoordinate dimension => tide (point none) row column)
        (centralCoordinate time) := by
      exact ((continuous_apply column).continuousAt.comp
        ((continuous_apply row).continuousAt.comp hT))
    exact (hrow.mul hentry).mul hcolumn
  have hinner (row : Fin dimension) (s : Finset (Fin dimension)) : ContinuousAt
      (fun point : LocalCoordinate dimension =>
        ∑ column ∈ s, point (some row) * tide (point none) row column *
          point (some column)) (centralCoordinate time) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert column s fresh ih =>
      simp only [Finset.sum_insert fresh]
      change ContinuousAt
        ((fun point : LocalCoordinate dimension =>
          point (some row) * tide (point none) row column * point (some column)) +
         (fun point : LocalCoordinate dimension =>
          ∑ column ∈ s, point (some row) * tide (point none) row column *
            point (some column))) (centralCoordinate time)
      exact (hterm row column).add ih
  have houter (s : Finset (Fin dimension)) : ContinuousAt
      (fun point : LocalCoordinate dimension =>
        ∑ row ∈ s, ∑ column : Fin dimension,
          point (some row) * tide (point none) row column * point (some column))
      (centralCoordinate time) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert row s fresh ih =>
      simp only [Finset.sum_insert fresh]
      change ContinuousAt
        ((fun point : LocalCoordinate dimension =>
          ∑ column : Fin dimension,
            point (some row) * tide (point none) row column * point (some column)) +
         (fun point : LocalCoordinate dimension =>
          ∑ row ∈ s, ∑ column : Fin dimension,
            point (some row) * tide (point none) row column * point (some column)))
          (centralCoordinate time)
      exact (hinner row Finset.univ).add ih
  change ContinuousAt
    (fun point : LocalCoordinate dimension =>
      1 + ∑ row : Fin dimension, ∑ column : Fin dimension,
        point (some row) * tide (point none) row column * point (some column))
    (centralCoordinate time)
  exact (houter Finset.univ).const_add 1

/-- Smoothness in time gives a positive-lapse spacetime neighborhood
around each point of the central line. -/
theorem local_metric_lapse_positive_near_central
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (htide : ContinuousAt tide time) :
    ∀ᶠ point in nhds (centralCoordinate time), 0 < localMetricLapse tide point := by
  have hpos : Set.Ioi (0 : ℝ) ∈
      nhds (localMetricLapse tide (centralCoordinate time)) := by
    rw [local_metric_lapse_central]
    exact isOpen_Ioi.mem_nhds (by norm_num)
  exact (local_metric_lapse_continuousAt_central tide time htide).tendsto.eventually hpos

theorem coordinate_shift_spatial_entry_hasDerivAt
    (point : LocalCoordinate dimension) (axis row : Fin dimension) :
    HasDerivAt
      (fun offset : ℝ => coordinateShift point (some axis) offset (some row))
      (if row = axis then 1 else 0) 0 := by
  by_cases equal : row = axis
  · subst row
    simpa [coordinateShift] using
      (hasDerivAt_id (0 : ℝ)).const_add (point (some axis))
  · simpa [coordinateShift, equal] using
      (hasDerivAt_const (0 : ℝ) (point (some row)))

/-- Exact first spatial derivative of the time-dependent quadratic form,
before using symmetry of the tide. -/
theorem local_metric_quadratic_spatial_hasDerivAt
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) (axis : Fin dimension) :
    HasDerivAt
      (fun offset : ℝ => localMetricQuadratic tide
        (coordinateShift point (some axis) offset))
      (∑ row : Fin dimension, ∑ column : Fin dimension,
        ((if row = axis then 1 else 0) * tide (point none) row column *
          point (some column) +
         point (some row) * tide (point none) row column *
          (if column = axis then 1 else 0))) 0 := by
  have hterm (row column : Fin dimension) : HasDerivAt
      (fun offset : ℝ =>
        (coordinateShift point (some axis) offset) (some row) *
          tide (point none) row column *
          (coordinateShift point (some axis) offset) (some column))
      ((if row = axis then 1 else 0) * tide (point none) row column *
          point (some column) +
       point (some row) * tide (point none) row column *
          (if column = axis then 1 else 0)) 0 := by
    convert ((coordinate_shift_spatial_entry_hasDerivAt point axis row).mul_const
      (tide (point none) row column)).mul
      (coordinate_shift_spatial_entry_hasDerivAt point axis column) using 1 <;>
      simp [coordinateShift]
  have hsum : HasDerivAt
      (fun offset : ℝ => ∑ row : Fin dimension, ∑ column : Fin dimension,
        (coordinateShift point (some axis) offset) (some row) *
          tide (point none) row column *
          (coordinateShift point (some axis) offset) (some column))
      (∑ row : Fin dimension, ∑ column : Fin dimension,
        ((if row = axis then 1 else 0) * tide (point none) row column *
          point (some column) +
         point (some row) * tide (point none) row column *
          (if column = axis then 1 else 0))) 0 := by
    apply HasDerivAt.fun_sum
    intro row _
    apply HasDerivAt.fun_sum
    intro column _
    exact hterm row column
  convert hsum using 1
  funext offset
  simp [localMetricQuadratic, coordinateShift]

theorem local_metric_lapse_spatial_partial
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) (axis : Fin dimension) :
    coordinatePartial (localMetricLapse tide) (some axis) point =
      ∑ row : Fin dimension, ∑ column : Fin dimension,
        ((if row = axis then 1 else 0) * tide (point none) row column *
          point (some column) +
         point (some row) * tide (point none) row column *
          (if column = axis then 1 else 0)) := by
  have h := (local_metric_quadratic_spatial_hasDerivAt tide point axis).const_add 1
  simpa [coordinatePartial, localMetricLapse] using h.deriv

theorem local_metric_lapse_spatial_partial_symmetric
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) (axis : Fin dimension)
    (symmetric : ∀ row column, tide (point none) row column =
      tide (point none) column row) :
    coordinatePartial (localMetricLapse tide) (some axis) point =
      2 * ∑ column : Fin dimension,
        tide (point none) axis column * point (some column) := by
  rw [local_metric_lapse_spatial_partial]
  simp only [Finset.sum_add_distrib]
  simp [symmetric, mul_comm]
  ring

/-- Coordinate Christoffel symbols of the metric on its nondegenerate region. -/
noncomputable def localChristoffel
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension)
    (upper lowerFirst lowerSecond : Option (Fin dimension)) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ contracted : Option (Fin dimension),
      localInverseMetric tide point upper contracted *
        (coordinatePartial
            (fun p => localMetric tide p contracted lowerSecond) lowerFirst point +
         coordinatePartial
            (fun p => localMetric tide p contracted lowerFirst) lowerSecond point -
         coordinatePartial
            (fun p => localMetric tide p lowerFirst lowerSecond) contracted point)

theorem local_metric_mixed_partial_zero
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension)
    (axis : Option (Fin dimension)) (row : Fin dimension) :
    coordinatePartial (fun p => localMetric tide p (some row) none) axis point = 0 := by
  simp [coordinatePartial, localMetric]

theorem local_metric_time_spatial_partial_zero
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension)
    (axis : Option (Fin dimension)) (column : Fin dimension) :
    coordinatePartial (fun p => localMetric tide p none (some column)) axis point = 0 := by
  simp [coordinatePartial, localMetric]

theorem local_metric_spatial_partial_zero
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension)
    (axis : Option (Fin dimension)) (row column : Fin dimension) :
    coordinatePartial (fun p => localMetric tide p (some row) (some column))
      axis point = 0 := by
  simp [coordinatePartial, localMetric]

theorem local_metric_time_partial
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension)
    (axis : Option (Fin dimension)) :
    coordinatePartial (fun p => localMetric tide p none none) axis point =
      -coordinatePartial (localMetricLapse tide) axis point := by
  simp [coordinatePartial, localMetric]

theorem local_christoffel_spatial_time_time
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) (row : Fin dimension) :
    localChristoffel tide point (some row) none none =
      (1 / 2 : ℝ) * coordinatePartial (localMetricLapse tide) (some row) point := by
  simp [localChristoffel, Fintype.sum_option, localInverseMetric,
    local_metric_mixed_partial_zero, local_metric_time_partial]

theorem local_christoffel_spatial_time_time_eq_tidal_action
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) (row : Fin dimension)
    (symmetric : ∀ i j, tide (point none) i j = tide (point none) j i) :
    localChristoffel tide point (some row) none none =
      ∑ column : Fin dimension,
        tide (point none) row column * point (some column) := by
  rw [local_christoffel_spatial_time_time,
    local_metric_lapse_spatial_partial_symmetric tide point row symmetric]
  ring

theorem local_christoffel_spatial_mixed_zero
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension) (upper lower : Fin dimension) :
    localChristoffel tide point (some upper) (some lower) none = 0 := by
  simp [localChristoffel, Fintype.sum_option, localInverseMetric,
    local_metric_mixed_partial_zero, local_metric_time_spatial_partial_zero,
    local_metric_spatial_partial_zero]

theorem local_metric_partial_central_zero
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (axis first second : Option (Fin dimension)) :
    coordinatePartial (fun p => localMetric tide p first second) axis
      (centralCoordinate time) = 0 := by
  cases first with
  | none =>
    cases second with
    | none =>
      rw [local_metric_time_partial]
      cases axis with
      | none => rw [local_metric_lapse_time_partial_central]; simp
      | some i => rw [local_metric_lapse_spatial_partial_central]; simp
    | some j => exact local_metric_time_spatial_partial_zero tide _ axis j
  | some i =>
    cases second with
    | none => exact local_metric_mixed_partial_zero tide _ axis i
    | some j => exact local_metric_spatial_partial_zero tide _ axis i j

/-- Every connection coefficient vanishes along the central line. -/
theorem local_christoffel_central_zero
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (upper first second : Option (Fin dimension)) :
    localChristoffel tide (centralCoordinate time) upper first second = 0 := by
  simp [localChristoffel, local_metric_partial_central_zero]

theorem local_christoffel_spatial_time_time_partial_central
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (row column : Fin dimension)
    (symmetric : ∀ i j, tide time i j = tide time j i) :
    coordinatePartial
      (fun point => localChristoffel tide point (some row) none none)
      (some column) (centralCoordinate time) = tide time row column := by
  have hfun : (fun offset : ℝ =>
      localChristoffel tide
        (coordinateShift (centralCoordinate time) (some column) offset)
        (some row) none none) =
      fun offset => tide time row column * offset := by
    funext offset
    rw [local_christoffel_spatial_time_time_eq_tidal_action]
    · simp [coordinate_shift_central_spatial_time,
        coordinate_shift_central_spatial_entry]
    · simpa [coordinate_shift_central_spatial_time] using symmetric
  change deriv
    (fun offset : ℝ =>
      localChristoffel tide
        (coordinateShift (centralCoordinate time) (some column) offset)
        (some row) none none) 0 = tide time row column
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (tide time row column)).deriv

theorem local_christoffel_spatial_mixed_time_partial_zero
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (upper lower : Fin dimension) :
    coordinatePartial
      (fun point => localChristoffel tide point (some upper) (some lower) none)
      none (centralCoordinate time) = 0 := by
  have h : (fun point : LocalCoordinate dimension =>
      localChristoffel tide point (some upper) (some lower) none) =
      fun _ => (0 : ℝ) := by
    funext point
    exact local_christoffel_spatial_mixed_zero tide point upper lower
  rw [h]
  simp [coordinatePartial]

/-- Coordinate Riemann tensor with the manuscript's convention:
`R^a{}_{bcd}=∂_c Γ^a_{db}-∂_d Γ^a_{cb}
  +Γ^a_{ce}Γ^e_{db}-Γ^a_{de}Γ^e_{cb}`. -/
noncomputable def localRiemann
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (point : LocalCoordinate dimension)
    (upper carried firstDirection secondDirection : Option (Fin dimension)) : ℝ :=
  coordinatePartial
      (fun p => localChristoffel tide p upper secondDirection carried)
      firstDirection point -
    coordinatePartial
      (fun p => localChristoffel tide p upper firstDirection carried)
      secondDirection point +
    (∑ contracted : Option (Fin dimension),
      localChristoffel tide point upper firstDirection contracted *
        localChristoffel tide point contracted secondDirection carried) -
    (∑ contracted : Option (Fin dimension),
      localChristoffel tide point upper secondDirection contracted *
        localChristoffel tide point contracted firstDirection carried)

/-- The exact tidal component, including its sign, follows from the
coordinate metric and the source convention for Riemann curvature. -/
theorem local_riemann_tidal_central
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (row column : Fin dimension)
    (symmetric : ∀ i j, tide time i j = tide time j i) :
    localRiemann tide (centralCoordinate time)
      (some row) none (some column) none = tide time row column := by
  simp [localRiemann, local_christoffel_central_zero,
    local_christoffel_spatial_mixed_time_partial_zero,
    local_christoffel_spatial_time_time_partial_central, symmetric]

/-- Unit coordinate velocity of the central worldline. -/
def centralVelocity : LocalCoordinate dimension :=
  fun index => if index = none then 1 else 0

/-- Constant spatial coordinate basis vector. -/
def spatialBasis (row : Fin dimension) : LocalCoordinate dimension :=
  fun index => if index = some row then 1 else 0

theorem central_coordinate_component_hasDerivAt
    (time : ℝ) (index : Option (Fin dimension)) :
    HasDerivAt
      (fun t : ℝ => centralCoordinate (dimension := dimension) t index)
      (centralVelocity index) time := by
  cases index with
  | none =>
    change HasDerivAt id 1 time
    exact hasDerivAt_id time
  | some row =>
    simpa [centralCoordinate, centralVelocity] using
      (hasDerivAt_const time (0 : ℝ))

theorem central_coordinate_component_acceleration_zero
    (time : ℝ) (index : Option (Fin dimension)) :
    deriv (fun t : ℝ => deriv
      (fun s : ℝ => centralCoordinate (dimension := dimension) s index) t)
      time = 0 := by
  have hfun : (fun t : ℝ => deriv
      (fun s : ℝ => centralCoordinate (dimension := dimension) s index) t) =
      fun _ => centralVelocity index := by
    funext t
    exact (central_coordinate_component_hasDerivAt t index).deriv
  rw [hfun]
  simp

/-- The central curve satisfies the coordinate geodesic equation. -/
theorem central_line_geodesic_equation
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (upper : Option (Fin dimension)) :
    deriv (fun t : ℝ => deriv
        (fun s : ℝ => centralCoordinate (dimension := dimension) s upper) t)
        time +
      (∑ first : Option (Fin dimension), ∑ second : Option (Fin dimension),
        localChristoffel tide (centralCoordinate time) upper first second *
          centralVelocity first * centralVelocity second) = 0 := by
  simp [central_coordinate_component_acceleration_zero,
    local_christoffel_central_zero]

/-- The metric speed of the central line is exactly minus one. -/
theorem central_line_unit_timelike
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) :
    (∑ first : Option (Fin dimension), ∑ second : Option (Fin dimension),
      centralVelocity first * localMetric tide (centralCoordinate time) first second *
        centralVelocity second) = -1 := by
  simp [centralVelocity, localMetric,
    local_metric_lapse_central]

/-- Each spatial coordinate basis vector obeys parallel transport
along the central geodesic. -/
theorem central_spatial_frame_parallel_equation
    (tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (upper : Option (Fin dimension)) (row : Fin dimension) :
    deriv (fun _ : ℝ => spatialBasis (dimension := dimension) row upper) time +
      (∑ first : Option (Fin dimension), ∑ second : Option (Fin dimension),
        localChristoffel tide (centralCoordinate time) upper first second *
          centralVelocity first * spatialBasis row second) = 0 := by
  simp [local_christoffel_central_zero]

end Continuance.TidalReconstruction
