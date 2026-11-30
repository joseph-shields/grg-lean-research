import Continuance.TidalReconstruction.Whitening

/-!
# Constant basis and clock scaling for PUB03 Proposition 4.2

The source distinguishes an invertible material basis, a positive ruler
factor, and a positive clock factor. These algebraic lemmas expose each
transformation before binding it to the actual differentiated motion.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- Congruence of a material matrix under a constant basis change. -/
noncomputable def materialBasisCongruence
    (basis matrix : Matrix (Fin dimension) (Fin dimension) ℝ) :=
  basis.transpose * matrix * basis

/-- The material Gram and tide matrices transform by the same
congruence when the columns of the position are relabelled. -/
theorem position_basis_gram_and_tide
    (position tide basis : Matrix (Fin dimension) (Fin dimension) ℝ) :
    (position * basis).transpose * (position * basis) =
      materialBasisCongruence basis (position.transpose * position) ∧
    (position * basis).transpose * tide * (position * basis) =
      materialBasisCongruence basis (position.transpose * tide * position) := by
  constructor <;> simp only [materialBasisCongruence, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Differentiation commutes with multiplying a matrix history on the
right by a constant material basis. -/
theorem constant_right_basis_derivative
    (interval : Set ℝ) (time : ℝ)
    (history : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (derivative basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (has_derivative : HasDerivWithinAt history derivative interval time) :
    HasDerivWithinAt (fun t => history t * basis)
      (derivative * basis) interval time := by
  have constant_derivative : HasDerivWithinAt
      (fun _ : ℝ => basis) 0 interval time := by
    apply hasDerivWithinAt_pi.mpr
    intro row
    apply hasDerivWithinAt_pi.mpr
    intro column
    exact hasDerivWithinAt_const (x := time) (s := interval)
      (c := basis row column)
  simpa only [Matrix.mul_zero, add_zero] using
    matrix_mul_hasDerivWithinAt interval time history (fun _ => basis)
      derivative 0 has_derivative constant_derivative

/-- Congruence by a constant matrix commutes with every existing
within-interval derivative, including at admitted endpoints. -/
theorem constant_basis_congruence_derivative
    (interval : Set ℝ) (time : ℝ)
    (history : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (derivative basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (has_derivative : HasDerivWithinAt history derivative interval time) :
    HasDerivWithinAt
      (fun t => materialBasisCongruence basis (history t))
      (materialBasisCongruence basis derivative) interval time := by
  have constant_derivative : HasDerivWithinAt
      (fun _ : ℝ => basis.transpose) 0 interval time := by
    apply hasDerivWithinAt_pi.mpr
    intro row
    apply hasDerivWithinAt_pi.mpr
    intro column
    exact hasDerivWithinAt_const (x := time) (s := interval)
      (c := basis.transpose row column)
  have left_derivative : HasDerivWithinAt
      (fun t => basis.transpose * history t)
      (basis.transpose * derivative) interval time := by
    simpa only [Matrix.zero_mul, zero_add] using
      matrix_mul_hasDerivWithinAt interval time (fun _ => basis.transpose)
        history 0 derivative constant_derivative has_derivative
  exact constant_right_basis_derivative interval time
    (fun t => basis.transpose * history t)
    (basis.transpose * derivative) basis left_derivative

/-- Entrywise C² matrix histories remain C² after right
multiplication by a constant matrix. -/
theorem entrywise_C2_right_basis
    (interval : Set ℝ)
    (history : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (smooth : ∀ row column,
      ContDiffOn ℝ 2 (fun time => history time row column) interval) :
    ∀ row column,
      ContDiffOn ℝ 2 (fun time => (history time * basis) row column) interval := by
  intro row column
  have result : ContDiffOn ℝ 2
      (fun time => ∑ index : Fin dimension,
        history time row index * basis index column) interval := by
    apply ContDiffOn.sum
    intro index _
    exact (smooth row index).mul contDiffOn_const
  simpa only [Matrix.mul_apply] using result

/-- Entrywise C² matrix histories remain C² after left
multiplication by a constant matrix. -/
theorem entrywise_C2_left_basis
    (interval : Set ℝ)
    (history : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (smooth : ∀ row column,
      ContDiffOn ℝ 2 (fun time => history time row column) interval) :
    ∀ row column,
      ContDiffOn ℝ 2 (fun time => (basis * history time) row column) interval := by
  intro row column
  have result : ContDiffOn ℝ 2
      (fun time => ∑ index : Fin dimension,
        basis row index * history time index column) interval := by
    apply ContDiffOn.sum
    intro index _
    exact contDiffOn_const.mul (smooth index column)
  simpa only [Matrix.mul_apply] using result

/-- The constant basis congruence of a source C² Gram history has
the same entrywise regularity on the admitted interval. -/
theorem entrywise_C2_basis_congruence
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (smooth : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval) :
    ∀ row column,
      ContDiffOn ℝ 2
        (fun time => materialBasisCongruence basis (gram time) row column)
        interval := by
  intro row column
  exact entrywise_C2_right_basis interval
    (fun time => basis.transpose * gram time) basis
    (entrywise_C2_left_basis interval gram basis.transpose smooth)
    row column

/-- Invertible basis congruence retains positive definiteness of
the source Gram matrix. -/
theorem positive_gram_basis_congruence
    (gram basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (positive : gram.PosDef) (basis_unit : IsUnit basis) :
    (materialBasisCongruence basis gram).PosDef := by
  simpa only [materialBasisCongruence,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    positive.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit basis_unit)

/-- The canonical first and second Gram derivatives of the source C²
history transform by constant material congruence at every admitted
time, including interval endpoints. -/
theorem canonical_gram_derivatives_basis
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (basis : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∀ time ∈ interval,
      gramFirstDerivativeWithin interval
          (fun t => materialBasisCongruence basis (gram t)) time =
        materialBasisCongruence basis
          (gramFirstDerivativeWithin interval gram time) ∧
      gramSecondDerivativeWithin interval
          (fun t => materialBasisCongruence basis (gram t)) time =
        materialBasisCongruence basis
          (gramSecondDerivativeWithin interval gram time) := by
  let transformed := fun t => materialBasisCongruence basis (gram t)
  let first := gramFirstDerivativeWithin interval gram
  let second := gramSecondDerivativeWithin interval gram
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval connected nontrivial
  obtain ⟨_, _, _, first_derivative, second_derivative⟩ :=
    canonical_gram_data_of_entrywise_C2 interval connected nontrivial gram gram_C2
  have first_eq (time : ℝ) (inside : time ∈ interval) :
      gramFirstDerivativeWithin interval transformed time =
        materialBasisCongruence basis (first time) := by
    apply Matrix.ext
    intro row column
    have derivative := constant_basis_congruence_derivative interval time gram
      (first time) basis (first_derivative time inside)
    have entry := (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp derivative) row)) column
    exact entry.derivWithin (unique.uniqueDiffWithinAt inside)
  intro time inside
  refine ⟨first_eq time inside, ?_⟩
  have transformed_second := constant_basis_congruence_derivative interval time
    first (second time) basis (second_derivative time inside)
  apply Matrix.ext
  intro row column
  have transformed_entry := (hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp transformed_second) row)) column
  have canonical_entry : HasDerivWithinAt
      (fun t => gramFirstDerivativeWithin interval transformed t row column)
      (materialBasisCongruence basis (second time) row column)
      interval time := by
    apply transformed_entry.congr_of_mem
    · intro t ht
      exact congrArg (fun matrix => matrix row column) (first_eq t ht)
    · exact inside
  exact canonical_entry.derivWithin (unique.uniqueDiffWithinAt inside)

/-- The actual position-velocity skew pairing follows the same basis
congruence. -/
theorem relative_motion_pairing_basis
    (position velocity basis : Matrix (Fin dimension) (Fin dimension) ℝ) :
    relativeMotionPairing (position * basis) (velocity * basis) =
      materialBasisCongruence basis
        (relativeMotionPairing position velocity) := by
  simp only [relativeMotionPairing, materialBasisCongruence,
    Matrix.transpose_mul, Matrix.mul_sub, sub_mul, Matrix.mul_assoc]

/-- A basis congruence preserves the generalized characteristic roots
including their algebraic multiplicities. -/
theorem material_basis_pencil_roots
    (position tide basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (positive : (position.transpose * position).PosDef)
    (basis_unit : IsUnit basis) :
    (materialPencilPolynomial
      (materialBasisCongruence basis (position.transpose * tide * position))
      (materialBasisCongruence basis (position.transpose * position))).roots =
      tide.charpoly.roots := by
  obtain ⟨gram_identity, tide_identity⟩ :=
    position_basis_gram_and_tide position tide basis
  have position_unit := position_isUnit_of_posDef_gram position positive
  have product_unit : IsUnit (position * basis) := position_unit.mul basis_unit
  have product_positive :
      ((position * basis).transpose * (position * basis)).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (position * basis)
        (Matrix.mulVec_injective_of_isUnit product_unit)
  exact material_pencil_roots_with_multiplicity (position * basis) tide
    (materialBasisCongruence basis (position.transpose * position))
    (materialBasisCongruence basis (position.transpose * tide * position))
    (by simpa only [gram_identity] using product_positive)
    gram_identity tide_identity

/-- The manuscript's explicit material formula is covariant under a
constant invertible relabelling of the connecting-vector columns. -/
theorem material_form_basis_covariance
    (basis gram shapeDerivative secondDerivative skew :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (basis_unit : IsUnit basis) :
    materialTidalForm (materialBasisCongruence basis gram)⁻¹
      (materialBasisCongruence basis shapeDerivative)
      (materialBasisCongruence basis secondDerivative)
      (materialBasisCongruence basis skew) =
    materialBasisCongruence basis
      (materialTidalForm gram⁻¹ shapeDerivative secondDerivative skew) := by
  have basis_det : IsUnit basis.det :=
    (Matrix.isUnit_iff_isUnit_det basis).mp basis_unit
  have transpose_det : IsUnit basis.transpose.det := by
    simpa only [Matrix.det_transpose] using basis_det
  have right_inverse : basis * basis⁻¹ = 1 :=
    Matrix.mul_nonsing_inv basis basis_det
  have left_inverse : basis.transpose⁻¹ * basis.transpose = 1 :=
    Matrix.nonsing_inv_mul basis.transpose transpose_det
  have inverse_congruence :
      (materialBasisCongruence basis gram)⁻¹ =
        basis⁻¹ * gram⁻¹ * basis.transpose⁻¹ := by
    simp only [materialBasisCongruence, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have congruence_sub :
      materialBasisCongruence basis shapeDerivative -
        materialBasisCongruence basis skew =
      materialBasisCongruence basis (shapeDerivative - skew) := by
    simp only [materialBasisCongruence, Matrix.mul_sub, sub_mul]
  have congruence_add :
      materialBasisCongruence basis shapeDerivative +
        materialBasisCongruence basis skew =
      materialBasisCongruence basis (shapeDerivative + skew) := by
    simp only [materialBasisCongruence, Matrix.mul_add, add_mul]
  have quadratic :
      materialBasisCongruence basis (shapeDerivative - skew) *
        (basis⁻¹ * gram⁻¹ * basis.transpose⁻¹) *
        materialBasisCongruence basis (shapeDerivative + skew) =
      materialBasisCongruence basis
        ((shapeDerivative - skew) * gram⁻¹ * (shapeDerivative + skew)) := by
    dsimp [materialBasisCongruence]
    calc
      (basis.transpose * (shapeDerivative - skew) * basis) *
          (basis⁻¹ * gram⁻¹ * basis.transpose⁻¹) *
          (basis.transpose * (shapeDerivative + skew) * basis) =
        basis.transpose * (shapeDerivative - skew) * (basis * basis⁻¹) *
          gram⁻¹ * (basis.transpose⁻¹ * basis.transpose) *
          (shapeDerivative + skew) * basis := by noncomm_ring
      _ = basis.transpose *
          ((shapeDerivative - skew) * gram⁻¹ * (shapeDerivative + skew)) *
          basis := by
        rw [right_inverse, left_inverse]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
  dsimp [materialTidalForm]
  rw [congruence_sub, congruence_add, inverse_congruence, quadratic]
  simp only [materialBasisCongruence, Matrix.mul_sub, sub_mul,
    Matrix.smul_mul, Matrix.mul_smul]

/-- A constant common ruler is the scalar special case of a material
basis congruence. -/
theorem ruler_basis_congruence
    (length : ℝ) (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) :
    materialBasisCongruence (length • (1 : Matrix (Fin dimension) (Fin dimension) ℝ))
      matrix = (length ^ 2) • matrix := by
  simp only [materialBasisCongruence, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  simp only [pow_two]

/-- The material formula has weight two under a positive or negative
common spatial scale; the manuscript uses a positive ruler factor. -/
theorem material_form_ruler_scale
    (length : ℝ)
    (gram shapeDerivative secondDerivative skew :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (length_ne : length ≠ 0) (positive : gram.PosDef) :
    materialTidalForm ((length ^ 2) • gram)⁻¹
      ((length ^ 2) • shapeDerivative)
      ((length ^ 2) • secondDerivative)
      ((length ^ 2) • skew) =
      (length ^ 2) • materialTidalForm gram⁻¹
        shapeDerivative secondDerivative skew := by
  have length_sq_ne : length ^ 2 ≠ 0 := pow_ne_zero _ length_ne
  letI : Invertible (length ^ 2) := invertibleOfNonzero length_sq_ne
  have inverse_scale : ((length ^ 2) • gram)⁻¹ =
      (length ^ 2)⁻¹ • gram⁻¹ := by
    simpa only [invOf_eq_inv] using
      Matrix.inv_smul (A := gram) (length ^ 2)
        ((Matrix.isUnit_iff_isUnit_det gram).mp positive.isUnit)
  have quadratic :
      ((length ^ 2) • shapeDerivative - (length ^ 2) • skew) *
        (((length ^ 2) • gram)⁻¹) *
        ((length ^ 2) • shapeDerivative + (length ^ 2) • skew) =
      (length ^ 2) • ((shapeDerivative - skew) * gram⁻¹ *
        (shapeDerivative + skew)) := by
    rw [inverse_scale, ← smul_sub, ← smul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  dsimp [materialTidalForm]
  rw [quadratic]
  simp only [smul_sub, smul_smul, mul_comm]

/-- Clock reparameterization of the material formula: the Gram is
fixed, first derivatives and skew carry one inverse clock factor,
and the second derivative carries two. -/
theorem material_form_clock_scale
    (clock : ℝ)
    (gramInverse shapeDerivative secondDerivative skew :
      Matrix (Fin dimension) (Fin dimension) ℝ) :
    materialTidalForm gramInverse⁻¹
      (clock⁻¹ • shapeDerivative) ((clock⁻¹ ^ 2) • secondDerivative)
      (clock⁻¹ • skew) =
      (clock⁻¹ ^ 2) • materialTidalForm gramInverse⁻¹
        shapeDerivative secondDerivative skew := by
  have quadratic :
      (clock⁻¹ • shapeDerivative - clock⁻¹ • skew) * gramInverse⁻¹ *
        (clock⁻¹ • shapeDerivative + clock⁻¹ • skew) =
      clock⁻¹ ^ 2 • ((shapeDerivative - skew) * gramInverse⁻¹ *
        (shapeDerivative + skew)) := by
    rw [← smul_sub, ← smul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [pow_two]
  dsimp [materialTidalForm]
  rw [quadratic]
  simp only [smul_sub, smul_smul, mul_comm]

/-- A nonzero uniform scaling of the material matrix rescales the
generalized characteristic parameter, with its entire root multiset. -/
theorem material_pencil_uniform_scale
    (material gram : Matrix (Fin dimension) (Fin dimension) ℝ)
    (scale : ℝ) (scale_ne : scale ≠ 0) :
    (materialPencilPolynomial (scale • material) gram).roots =
      (materialPencilPolynomial material gram).roots.map (scale * ·) := by
  let q : Polynomial ℝ := Polynomial.C scale⁻¹ * Polynomial.X
  let originalMatrix : Matrix (Fin dimension) (Fin dimension) (Polynomial ℝ) :=
    (Polynomial.X : Polynomial ℝ) •
      (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix gram -
      (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix material
  let scaledMatrix : Matrix (Fin dimension) (Fin dimension) (Polynomial ℝ) :=
    (Polynomial.X : Polynomial ℝ) •
      (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix gram -
      (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix (scale • material)
  have scalar_cancel : Polynomial.C scale * Polynomial.C scale⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ scale_ne, map_one]
  have matrix_scale : scaledMatrix =
      Polynomial.C scale • (Polynomial.compRingHom q).mapMatrix originalMatrix := by
    apply Matrix.ext
    intro row column
    simp only [scaledMatrix, originalMatrix, q, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
      map_sub, map_mul, Polynomial.coe_compRingHom_apply,
      Polynomial.X_comp, Polynomial.C_comp, smul_eq_mul]
    calc
      Polynomial.X * Polynomial.C (gram row column) -
          Polynomial.C scale * Polynomial.C (material row column) =
        (Polynomial.C scale * Polynomial.C scale⁻¹) * Polynomial.X *
            Polynomial.C (gram row column) -
          Polynomial.C scale * Polynomial.C (material row column) := by
            rw [scalar_cancel, one_mul]
      _ = Polynomial.C scale *
          ((Polynomial.C scale⁻¹ * Polynomial.X) *
            Polynomial.C (gram row column) -
            Polynomial.C (material row column)) := by ring
  have comp_det :
      (materialPencilPolynomial material gram).comp q =
        ((Polynomial.compRingHom q).mapMatrix originalMatrix).det := by
    change originalMatrix.det.comp q = _
    rw [← RingHom.map_det]
    rfl
  have scaled_polynomial :
      materialPencilPolynomial (scale • material) gram =
        Polynomial.C (scale ^ dimension) *
          (materialPencilPolynomial material gram).comp q := by
    change scaledMatrix.det = _
    rw [matrix_scale, Matrix.det_smul, ← comp_det]
    simp only [Fintype.card_fin, map_pow]
  rw [scaled_polynomial,
    Polynomial.roots_C_mul _ (pow_ne_zero _ scale_ne)]
  have inverse_unit : IsUnit scale⁻¹ :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero scale_ne)
  change ((materialPencilPolynomial material gram).comp
    (Polynomial.C scale⁻¹ * Polynomial.X)).roots = _
  rw [show Polynomial.C scale⁻¹ * Polynomial.X =
    Polynomial.C scale⁻¹ * Polynomial.X + Polynomial.C (0 : ℝ) by simp]
  rw [Polynomial.roots_comp_C_mul_X_add_C
    (materialPencilPolynomial material gram) scale⁻¹ 0 inverse_unit]
  simp only [sub_zero, Ring.inverse_eq_inv, inv_inv]

/-- The original time in clock coordinates τ = b t. -/
noncomputable def sourceTimeOfClock (clock clockTime : ℝ) : ℝ :=
  clock⁻¹ * clockTime

/-- The source interval expressed in the new clock coordinate. -/
noncomputable def clockInterval (clock : ℝ) (interval : Set ℝ) : Set ℝ :=
  sourceTimeOfClock clock ⁻¹' interval

/-- A positive constant clock conversion retains the manuscript's
non-singleton interval convention. -/
theorem clock_interval_source_shape
    (clock : ℝ) (positive : 0 < clock)
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial) :
    Set.OrdConnected (clockInterval clock interval) ∧
      (clockInterval clock interval).Nontrivial := by
  have clock_ne : clock ≠ 0 := positive.ne'
  have inverse_nonnegative : 0 ≤ clock⁻¹ := le_of_lt (inv_pos.mpr positive)
  have connected_clock : Set.OrdConnected (clockInterval clock interval) := by
    constructor
    intro x hx y hy z hz
    exact connected.out hx hy ⟨
      mul_le_mul_of_nonneg_left hz.1 inverse_nonnegative,
      mul_le_mul_of_nonneg_left hz.2 inverse_nonnegative⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := nontrivial
  have image_inside (value : ℝ) (inside : value ∈ interval) :
      clock * value ∈ clockInterval clock interval := by
    change clock⁻¹ * (clock * value) ∈ interval
    rwa [← mul_assoc, inv_mul_cancel₀ clock_ne, one_mul]
  exact ⟨connected_clock,
    ⟨clock * x, image_inside x hx, clock * y, image_inside y hy,
      fun equal => hxy (mul_left_cancel₀ clock_ne equal)⟩⟩

/-- A constant clock conversion preserves entrywise C² regularity
of the source Gram history on the transformed interval. -/
theorem entrywise_C2_clock_gram
    (clock : ℝ) (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (smooth : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval) :
    ∀ row column,
      ContDiffOn ℝ 2
        (fun τ => gram (sourceTimeOfClock clock τ) row column)
        (clockInterval clock interval) := by
  have inner_smooth : ContDiffOn ℝ 2 (sourceTimeOfClock clock)
      (clockInterval clock interval) := by
    change ContDiffOn ℝ 2 (fun τ : ℝ => clock⁻¹ * τ)
      (clockInterval clock interval)
    exact (contDiff_const.mul contDiff_id).contDiffOn
  have maps : Set.MapsTo (sourceTimeOfClock clock)
      (clockInterval clock interval) interval := by
    intro τ hτ
    exact hτ
  intro row column
  simpa only [Function.comp_def] using
    (smooth row column).comp inner_smooth maps

/-- The first derivative of a matrix history under a constant nonzero
clock conversion, proved entrywise in the source matrix topology. -/
theorem matrix_hasDerivWithinAt_clock
    (clock : ℝ) (interval : Set ℝ) (time : ℝ)
    (history : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (derivative : Matrix (Fin dimension) (Fin dimension) ℝ)
    (has_derivative : HasDerivWithinAt history derivative interval
      (sourceTimeOfClock clock time)) :
    HasDerivWithinAt (fun τ => history (sourceTimeOfClock clock τ))
      (clock⁻¹ • derivative) (clockInterval clock interval) time := by
  have inner_derivative :=
    (hasDerivAt_const_mul (x := time) clock⁻¹).hasDerivWithinAt
      (s := clockInterval clock interval)
  have maps : Set.MapsTo (sourceTimeOfClock clock)
      (clockInterval clock interval) interval := by
    intro τ hτ
    exact hτ
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have entry := (hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp has_derivative) row)) column
  have composed := entry.scomp time inner_derivative maps
  simpa only [Function.comp_def, Matrix.smul_apply, smul_eq_mul, mul_comm]
    using composed

/-- Scaling a matrix history by a constant scales its within-interval
derivative in the default entrywise topology. -/
theorem matrix_hasDerivWithinAt_const_smul
    (scalar : ℝ) (interval : Set ℝ) (time : ℝ)
    (history : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (derivative : Matrix (Fin dimension) (Fin dimension) ℝ)
    (has_derivative : HasDerivWithinAt history derivative interval time) :
    HasDerivWithinAt (fun t => scalar • history t)
      (scalar • derivative) interval time := by
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have entry := (hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp has_derivative) row)) column
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    entry.const_mul scalar

/-- The canonical H and K of the clock-reparameterized source C²
Gram history carry the exact inverse clock factors, at every admitted
time including endpoints. -/
theorem canonical_gram_derivatives_clock
    (clock : ℝ) (positive : 0 < clock)
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval) :
    ∀ time ∈ clockInterval clock interval,
      gramFirstDerivativeWithin (clockInterval clock interval)
          (fun τ => gram (sourceTimeOfClock clock τ)) time =
        clock⁻¹ • gramFirstDerivativeWithin interval gram
          (sourceTimeOfClock clock time) ∧
      gramSecondDerivativeWithin (clockInterval clock interval)
          (fun τ => gram (sourceTimeOfClock clock τ)) time =
        (clock⁻¹ ^ 2) • gramSecondDerivativeWithin interval gram
          (sourceTimeOfClock clock time) := by
  let newInterval := clockInterval clock interval
  let newGram := fun τ => gram (sourceTimeOfClock clock τ)
  let first := gramFirstDerivativeWithin interval gram
  let second := gramSecondDerivativeWithin interval gram
  obtain ⟨newConnected, newNontrivial⟩ :=
    clock_interval_source_shape clock positive interval connected nontrivial
  have unique := uniqueDiffOn_of_ordConnected_nontrivial newInterval
    newConnected newNontrivial
  obtain ⟨_, _, _, first_derivative, second_derivative⟩ :=
    canonical_gram_data_of_entrywise_C2 interval connected nontrivial gram gram_C2
  have first_eq (time : ℝ) (inside : time ∈ newInterval) :
      gramFirstDerivativeWithin newInterval newGram time =
        clock⁻¹ • first (sourceTimeOfClock clock time) := by
    apply Matrix.ext
    intro row column
    have transformed := matrix_hasDerivWithinAt_clock clock interval time
      gram (first (sourceTimeOfClock clock time))
      (first_derivative (sourceTimeOfClock clock time) inside)
    have entry := (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp transformed) row)) column
    exact entry.derivWithin (unique.uniqueDiffWithinAt inside)
  intro time inside
  refine ⟨first_eq time inside, ?_⟩
  have second_comp := matrix_hasDerivWithinAt_clock clock interval time
    first (second (sourceTimeOfClock clock time))
    (second_derivative (sourceTimeOfClock clock time) inside)
  have second_scaled := matrix_hasDerivWithinAt_const_smul clock⁻¹
    newInterval time (fun τ => first (sourceTimeOfClock clock τ))
    (clock⁻¹ • second (sourceTimeOfClock clock time)) second_comp
  apply Matrix.ext
  intro row column
  have scaled_entry := (hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp second_scaled) row)) column
  have canonical_entry : HasDerivWithinAt
      (fun τ => gramFirstDerivativeWithin newInterval newGram τ row column)
      ((clock⁻¹ • clock⁻¹ • second (sourceTimeOfClock clock time)) row column)
      newInterval time := by
    apply scaled_entry.congr_of_mem
    · intro τ hτ
      exact congrArg (fun matrix => matrix row column) (first_eq τ hτ)
    · exact inside
  have result := canonical_entry.derivWithin
    (unique.uniqueDiffWithinAt inside)
  change derivWithin
      (fun τ => gramFirstDerivativeWithin newInterval newGram τ row column)
      newInterval time =
    ((clock⁻¹ ^ 2) • second (sourceTimeOfClock clock time)) row column
  simpa only [smul_smul, pow_two] using result

/-- The actual position-velocity skew pairing carries one inverse
clock factor when velocity is expressed in the new unit. -/
theorem relative_motion_pairing_clock
    (position velocity : Matrix (Fin dimension) (Fin dimension) ℝ)
    (clock : ℝ) :
    relativeMotionPairing position (clock⁻¹ • velocity) =
      clock⁻¹ • relativeMotionPairing position velocity := by
  simp only [relativeMotionPairing, Matrix.transpose_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- A positive clock conversion carries an admitted compatible
Jacobi motion to another admitted motion on the rescaled interval. -/
noncomputable def compatibleMotionInClock
    (clock : ℝ)
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (motion : CompatibleJacobiMotion interval gram) :
    CompatibleJacobiMotion (clockInterval clock interval)
      (fun τ => gram (sourceTimeOfClock clock τ)) := by
  let newInterval := clockInterval clock interval
  let oldTime := sourceTimeOfClock clock
  let position := fun τ => motion.position (oldTime τ)
  let velocity := fun τ => clock⁻¹ • motion.velocity (oldTime τ)
  let tide := fun τ => (clock⁻¹ ^ 2) • motion.tide (oldTime τ)
  have maps : Set.MapsTo oldTime newInterval interval := by
    intro τ hτ
    exact hτ
  have continuous_inner : Continuous oldTime := by
    change Continuous (fun τ : ℝ => clock⁻¹ * τ)
    exact continuous_const.mul continuous_id
  have smooth_inner : ContDiff ℝ 2 oldTime := by
    change ContDiff ℝ 2 (fun τ : ℝ => clock⁻¹ * τ)
    exact contDiff_const.mul contDiff_id
  refine {
    position := position
    velocity := velocity
    tide := tide
    position_derivative := ?_
    velocity_derivative := ?_
    position_C2 := ?_
    tide_continuous := ?_
    tide_symmetric := ?_
    gram_agreement := ?_
  }
  · intro τ inside
    exact matrix_hasDerivWithinAt_clock clock interval τ motion.position
      (motion.velocity (oldTime τ)) (motion.position_derivative (oldTime τ) (maps inside))
  · intro τ inside
    have old_derivative := motion.velocity_derivative (oldTime τ) (maps inside)
    have composed := matrix_hasDerivWithinAt_clock clock interval τ motion.velocity
      (-(motion.tide (oldTime τ) * motion.position (oldTime τ))) old_derivative
    have scaled := matrix_hasDerivWithinAt_const_smul clock⁻¹ newInterval τ
      (fun s => motion.velocity (oldTime s))
      (clock⁻¹ • -(motion.tide (oldTime τ) * motion.position (oldTime τ))) composed
    simpa only [velocity, tide, position, smul_smul, pow_two,
      Matrix.smul_mul, smul_neg] using scaled
  · intro row column
    have source := motion.position_C2 row column
    have result := source.comp smooth_inner.contDiffOn maps
    simpa only [Function.comp_def, position] using result
  · convert
      (motion.tide_continuous.comp continuous_inner.continuousOn maps).const_smul
        (clock⁻¹ ^ 2) using 1
    funext τ
    rfl
  · intro τ inside
    simp only [tide, Matrix.transpose_smul,
      motion.tide_symmetric (oldTime τ) (maps inside)]
  · intro τ inside
    exact motion.gram_agreement (maps inside)

/-- The reparameterized source data satisfy the same C² positive-Gram
and compatible-motion model on the transformed interval. -/
theorem compatible_motion_clock_admitted
    (clock : ℝ) (positive : 0 < clock)
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram) :
    Set.OrdConnected (clockInterval clock interval) ∧
    (clockInterval clock interval).Nontrivial ∧
    (∀ row column,
      ContDiffOn ℝ 2
        (fun τ => gram (sourceTimeOfClock clock τ) row column)
        (clockInterval clock interval)) ∧
    (∀ τ ∈ clockInterval clock interval,
      (gram (sourceTimeOfClock clock τ)).PosDef) ∧
    Nonempty (CompatibleJacobiMotion (clockInterval clock interval)
      (fun τ => gram (sourceTimeOfClock clock τ))) := by
  obtain ⟨newConnected, newNontrivial⟩ :=
    clock_interval_source_shape clock positive interval connected nontrivial
  exact ⟨newConnected, newNontrivial,
    entrywise_C2_clock_gram clock interval gram gram_C2,
    (fun τ inside => gram_positive (sourceTimeOfClock clock τ) inside),
    ⟨compatibleMotionInClock clock interval gram motion⟩⟩

/-- The source clock clause: the transformed compatible motion has
canonical H, K and skew factors b⁻¹/b⁻², and every generalized tidal
eigenvalue, counted with algebraic multiplicity, scales by b⁻². -/
theorem compatible_motion_clock_covariance
    (clock : ℝ) (positive : 0 < clock)
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram) :
    let newInterval := clockInterval clock interval
    let newGram := fun τ => gram (sourceTimeOfClock clock τ)
    let newMotion := compatibleMotionInClock clock interval gram motion
    let oldSkew := (compatibleMotionSkewRecord initial_time motion).val
    let newSkew := (compatibleMotionSkewRecord (clock * initial_time) newMotion).val
    ∀ τ ∈ newInterval,
      let oldTime := sourceTimeOfClock clock τ
      let oldMaterial := materialTidalForm (gram oldTime)⁻¹
        (gramFirstDerivativeWithin interval gram oldTime)
        (gramSecondDerivativeWithin interval gram oldTime) oldSkew
      let newMaterial := materialTidalForm (newGram τ)⁻¹
        (gramFirstDerivativeWithin newInterval newGram τ)
        (gramSecondDerivativeWithin newInterval newGram τ) newSkew
      newMotion.position τ = motion.position oldTime ∧
      newMotion.tide τ = (clock⁻¹ ^ 2) • motion.tide oldTime ∧
      gramFirstDerivativeWithin newInterval newGram τ =
        clock⁻¹ • gramFirstDerivativeWithin interval gram oldTime ∧
      gramSecondDerivativeWithin newInterval newGram τ =
        (clock⁻¹ ^ 2) • gramSecondDerivativeWithin interval gram oldTime ∧
      newSkew = clock⁻¹ • oldSkew ∧
      newMaterial = (clock⁻¹ ^ 2) • oldMaterial ∧
      (materialPencilPolynomial newMaterial (newGram τ)).roots =
        (motion.tide oldTime).charpoly.roots.map ((clock⁻¹ ^ 2) * ·) ∧
      (newMotion.tide τ).charpoly.roots =
        (motion.tide oldTime).charpoly.roots.map ((clock⁻¹ ^ 2) * ·) := by
  intro newInterval newGram newMotion oldSkew newSkew τ inside
    oldTime oldMaterial newMaterial
  have old_inside : oldTime ∈ interval := inside
  have clock_ne : clock ≠ 0 := positive.ne'
  have initial_clock_time : sourceTimeOfClock clock (clock * initial_time) =
      initial_time := by
    simp only [sourceTimeOfClock, ← mul_assoc, inv_mul_cancel₀ clock_ne, one_mul]
  have new_skew_identity : newSkew = clock⁻¹ • oldSkew := by
    change relativeMotionPairing
      (motion.position (sourceTimeOfClock clock (clock * initial_time)))
      (clock⁻¹ • motion.velocity
        (sourceTimeOfClock clock (clock * initial_time))) =
      clock⁻¹ • oldSkew
    rw [initial_clock_time]
    exact relative_motion_pairing_clock (motion.position initial_time)
      (motion.velocity initial_time) clock
  obtain ⟨first_identity, second_identity⟩ :=
    canonical_gram_derivatives_clock clock positive interval connected
      nontrivial gram gram_C2 τ inside
  have material_identity : newMaterial = (clock⁻¹ ^ 2) • oldMaterial := by
    change materialTidalForm (gram oldTime)⁻¹
      (gramFirstDerivativeWithin newInterval newGram τ)
      (gramSecondDerivativeWithin newInterval newGram τ) newSkew =
      (clock⁻¹ ^ 2) • oldMaterial
    rw [first_identity, second_identity, new_skew_identity]
    exact material_form_clock_scale clock (gram oldTime)
      (gramFirstDerivativeWithin interval gram oldTime)
      (gramSecondDerivativeWithin interval gram oldTime) oldSkew
  obtain ⟨_, _, _, old_spectrum⟩ :=
    compatible_motion_material_pencil interval connected nontrivial
      initial_time initial_inside gram gram_C2 gram_positive motion
      oldTime old_inside
  have scale_ne : clock⁻¹ ^ 2 ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero clock_ne)
  have scaled_spectrum := material_pencil_uniform_scale oldMaterial
    (gram oldTime) (clock⁻¹ ^ 2) scale_ne
  obtain ⟨new_connected, new_nontrivial⟩ :=
    clock_interval_source_shape clock positive interval connected nontrivial
  have new_initial_inside : clock * initial_time ∈ newInterval := by
    change sourceTimeOfClock clock (clock * initial_time) ∈ interval
    rw [initial_clock_time]
    exact initial_inside
  have new_gram_C2 := entrywise_C2_clock_gram clock interval gram gram_C2
  have new_gram_positive : ∀ time ∈ newInterval, (newGram time).PosDef :=
    fun time time_inside => gram_positive (sourceTimeOfClock clock time) time_inside
  obtain ⟨_, _, _, new_spectrum⟩ :=
    compatible_motion_material_pencil newInterval new_connected new_nontrivial
      (clock * initial_time) new_initial_inside newGram new_gram_C2
      new_gram_positive newMotion τ inside
  have scaled_roots :
      (materialPencilPolynomial newMaterial (newGram τ)).roots =
        (motion.tide oldTime).charpoly.roots.map ((clock⁻¹ ^ 2) * ·) := by
    rw [material_identity]
    exact scaled_spectrum.trans (congrArg
      (fun roots => roots.map ((clock⁻¹ ^ 2) * ·)) old_spectrum)
  refine ⟨rfl, rfl, first_identity, second_identity,
    new_skew_identity, material_identity, scaled_roots, ?_⟩
  rw [← new_spectrum]
  exact scaled_roots

/-- A constant material column relabelling preserves the source
compatible-motion structure, with the same physical Jacobi tide. -/
noncomputable def compatibleMotionInBasis
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (motion : CompatibleJacobiMotion interval gram)
    (basis : Matrix (Fin dimension) (Fin dimension) ℝ) :
    CompatibleJacobiMotion interval
      (fun time => materialBasisCongruence basis (gram time)) := by
  refine {
    position := fun time => motion.position time * basis
    velocity := fun time => motion.velocity time * basis
    tide := motion.tide
    position_derivative := ?_
    velocity_derivative := ?_
    position_C2 := ?_
    tide_continuous := motion.tide_continuous
    tide_symmetric := motion.tide_symmetric
    gram_agreement := ?_
  }
  · intro time inside
    exact constant_right_basis_derivative interval time motion.position
      (motion.velocity time) basis (motion.position_derivative time inside)
  · intro time inside
    have transformed := constant_right_basis_derivative interval time
      motion.velocity (-(motion.tide time * motion.position time)) basis
      (motion.velocity_derivative time inside)
    simpa only [neg_mul, Matrix.mul_assoc] using transformed
  · exact entrywise_C2_right_basis interval motion.position basis
      motion.position_C2
  · intro time inside
    calc
      (motion.position time * basis).transpose * (motion.position time * basis) =
          materialBasisCongruence basis
            ((motion.position time).transpose * motion.position time) :=
        (position_basis_gram_and_tide
          (motion.position time) (motion.tide time) basis).1
      _ = materialBasisCongruence basis (gram time) :=
        congrArg (materialBasisCongruence basis) (motion.gram_agreement inside)

/-- Invertible constant basis relabelling retains positive C² Gram
data and a compatible Jacobi motion with the same tide. -/
theorem compatible_motion_basis_admitted
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram)
    (basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (basis_unit : IsUnit basis) :
    (∀ row column,
      ContDiffOn ℝ 2
        (fun time => materialBasisCongruence basis (gram time) row column)
        interval) ∧
    (∀ time ∈ interval, (materialBasisCongruence basis (gram time)).PosDef) ∧
    Nonempty (CompatibleJacobiMotion interval
      (fun time => materialBasisCongruence basis (gram time))) := by
  exact ⟨entrywise_C2_basis_congruence interval gram basis gram_C2,
    (fun time inside => positive_gram_basis_congruence (gram time) basis
      (gram_positive time inside) basis_unit),
    ⟨compatibleMotionInBasis interval gram motion basis⟩⟩

/-- The source's constant-basis clause assembled from the actual C²
Gram history, compatible motion, canonical H and K, conserved skew
record and generalized material spectrum. -/
theorem compatible_motion_material_basis_covariance
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram)
    (basis : Matrix (Fin dimension) (Fin dimension) ℝ)
    (basis_unit : IsUnit basis) :
    ∀ time ∈ interval,
      let transformedGram := fun t => materialBasisCongruence basis (gram t)
      let originalSkew := (compatibleMotionSkewRecord initial_time motion).val
      let transformedSkew := relativeMotionPairing
        (motion.position initial_time * basis) (motion.velocity initial_time * basis)
      let originalMaterial := materialTidalForm (gram time)⁻¹
        (gramFirstDerivativeWithin interval gram time)
        (gramSecondDerivativeWithin interval gram time) originalSkew
      let transformedMaterial := materialTidalForm (transformedGram time)⁻¹
        (gramFirstDerivativeWithin interval transformedGram time)
        (gramSecondDerivativeWithin interval transformedGram time) transformedSkew
      (motion.position time * basis).transpose * (motion.position time * basis) =
        transformedGram time ∧
      HasDerivWithinAt (fun t => motion.position t * basis)
        (motion.velocity time * basis) interval time ∧
      gramFirstDerivativeWithin interval transformedGram time =
        materialBasisCongruence basis
          (gramFirstDerivativeWithin interval gram time) ∧
      gramSecondDerivativeWithin interval transformedGram time =
        materialBasisCongruence basis
          (gramSecondDerivativeWithin interval gram time) ∧
      transformedSkew = materialBasisCongruence basis originalSkew ∧
      transformedMaterial = materialBasisCongruence basis originalMaterial ∧
      (materialPencilPolynomial transformedMaterial
        (transformedGram time)).roots = (motion.tide time).charpoly.roots := by
  intro time inside transformedGram originalSkew transformedSkew
    originalMaterial transformedMaterial
  have original_gram :
      (motion.position time).transpose * motion.position time = gram time :=
    motion.gram_agreement inside
  have position_gram :=
    (position_basis_gram_and_tide (motion.position time) (motion.tide time) basis).1
  have derivative := constant_right_basis_derivative interval time
    motion.position (motion.velocity time) basis
    (motion.position_derivative time inside)
  obtain ⟨first_identity, second_identity⟩ :=
    canonical_gram_derivatives_basis interval connected nontrivial gram gram_C2
      basis time inside
  have skew_identity := relative_motion_pairing_basis
    (motion.position initial_time) (motion.velocity initial_time) basis
  have transformed_skew_identity : transformedSkew =
      materialBasisCongruence basis originalSkew := by
    exact skew_identity
  have material_identity : originalMaterial =
      (motion.position time).transpose * motion.tide time *
        motion.position time :=
    material_tidal_form_of_compatible_motion interval connected nontrivial
      initial_time initial_inside gram gram_C2 gram_positive motion time inside
  have transformed_material_identity : transformedMaterial =
      materialBasisCongruence basis originalMaterial := by
    change materialTidalForm (materialBasisCongruence basis (gram time))⁻¹
      (gramFirstDerivativeWithin interval transformedGram time)
      (gramSecondDerivativeWithin interval transformedGram time)
      transformedSkew = materialBasisCongruence basis originalMaterial
    rw [first_identity, second_identity, transformed_skew_identity]
    exact material_form_basis_covariance basis (gram time)
      (gramFirstDerivativeWithin interval gram time)
      (gramSecondDerivativeWithin interval gram time) originalSkew basis_unit
  have position_positive :
      ((motion.position time).transpose * motion.position time).PosDef := by
    rw [original_gram]
    exact gram_positive time inside
  have spectrum := material_basis_pencil_roots (motion.position time)
    (motion.tide time) basis position_positive basis_unit
  refine ⟨?_, derivative, first_identity, second_identity,
    transformed_skew_identity, transformed_material_identity, ?_⟩
  · rw [position_gram, original_gram]
  · rw [transformed_material_identity, material_identity]
    change (materialPencilPolynomial
      (materialBasisCongruence basis
        ((motion.position time).transpose * motion.tide time * motion.position time))
      (materialBasisCongruence basis (gram time))).roots =
      (motion.tide time).charpoly.roots
    rw [← original_gram]
    exact spectrum

/-- A positive ruler factor supplies an invertible scalar material
basis in every finite dimension, including dimension zero. -/
theorem ruler_basis_isUnit
    (length : ℝ) (positive : 0 < length) :
    IsUnit (length • (1 : Matrix (Fin dimension) (Fin dimension) ℝ)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_smul, Matrix.det_one]
  exact mul_ne_zero (pow_ne_zero _ positive.ne') one_ne_zero

/-- The source ruler clause as a special invertible material basis:
all five matrices carry ℓ² and the full tidal root multiset remains
unchanged for an actual compatible motion. -/
theorem compatible_motion_ruler_covariance
    (length : ℝ) (positive : 0 < length)
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram) :
    ∀ time ∈ interval,
      let basis := length • (1 : Matrix (Fin dimension) (Fin dimension) ℝ)
      let newGram := fun t => materialBasisCongruence basis (gram t)
      let oldSkew := (compatibleMotionSkewRecord initial_time motion).val
      let newSkew := relativeMotionPairing
        (motion.position initial_time * basis) (motion.velocity initial_time * basis)
      let oldMaterial := materialTidalForm (gram time)⁻¹
        (gramFirstDerivativeWithin interval gram time)
        (gramSecondDerivativeWithin interval gram time) oldSkew
      let newMaterial := materialTidalForm (newGram time)⁻¹
        (gramFirstDerivativeWithin interval newGram time)
        (gramSecondDerivativeWithin interval newGram time) newSkew
      newGram time = (length ^ 2) • gram time ∧
      gramFirstDerivativeWithin interval newGram time =
        (length ^ 2) • gramFirstDerivativeWithin interval gram time ∧
      gramSecondDerivativeWithin interval newGram time =
        (length ^ 2) • gramSecondDerivativeWithin interval gram time ∧
      newSkew = (length ^ 2) • oldSkew ∧
      newMaterial = (length ^ 2) • oldMaterial ∧
      (materialPencilPolynomial newMaterial (newGram time)).roots =
        (motion.tide time).charpoly.roots := by
  intro time inside basis newGram oldSkew newSkew oldMaterial newMaterial
  obtain ⟨_, _, first_identity, second_identity, skew_identity,
      material_identity, spectrum⟩ :=
    compatible_motion_material_basis_covariance interval connected nontrivial
      initial_time initial_inside gram gram_C2 gram_positive motion basis
      (ruler_basis_isUnit length positive) time inside
  have skew_eq : newSkew = materialBasisCongruence basis oldSkew :=
    skew_identity
  have material_eq : newMaterial =
      materialBasisCongruence basis oldMaterial := material_identity
  refine ⟨ruler_basis_congruence length (gram time), ?_, ?_, ?_, ?_, spectrum⟩
  · rw [first_identity]
    exact ruler_basis_congruence length
      (gramFirstDerivativeWithin interval gram time)
  · rw [second_identity]
    exact ruler_basis_congruence length
      (gramSecondDerivativeWithin interval gram time)
  · rw [skew_eq]
    exact ruler_basis_congruence length oldSkew
  · rw [material_eq]
    exact ruler_basis_congruence length oldMaterial


end Continuance.TidalReconstruction
