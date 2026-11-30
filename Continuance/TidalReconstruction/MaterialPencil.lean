import Continuance.TidalReconstruction.MotionFibre
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Material tide and characteristic pencil for PUB03 Proposition 4.1

The material matrix is derived from the actual first and second Gram
derivatives. Polynomial congruence preserves the complete root multiset,
including repeated roots.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- The material tidal matrix specified in the manuscript. -/
noncomputable def materialTidalForm
    (gramInverse shapeDerivative secondDerivative skew :
      Matrix (Fin dimension) (Fin dimension) ℝ) :
    Matrix (Fin dimension) (Fin dimension) ℝ :=
  (1 / 4 : ℝ) • ((shapeDerivative - skew) * gramInverse *
    (shapeDerivative + skew)) - (1 / 2 : ℝ) • secondDerivative

/-- The Gram of the forced velocity is the quadratic material term. -/
theorem forced_velocity_gram_material_term
    (position velocity gram shapeDerivative skew :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_positive : gram.PosDef)
    (gram_agreement : position.transpose * position = gram)
    (shape_identity : shapeDerivative =
      position.transpose * velocity + velocity.transpose * position)
    (record_identity : skew = relativeMotionPairing position velocity) :
    velocity.transpose * velocity =
      (1 / 4 : ℝ) • ((shapeDerivative - skew) * gram⁻¹ *
        (shapeDerivative + skew)) := by
  have position_unit := position_isUnit_of_posDef_gram position
    (by rw [gram_agreement]; exact gram_positive)
  have position_inverse : position * position⁻¹ = 1 :=
    Matrix.mul_nonsing_inv position
      ((Matrix.isUnit_iff_isUnit_det position).mp position_unit)
  have gram_inverse : gram⁻¹ * (position.transpose * position) = 1 := by
    rw [gram_agreement]
    exact Matrix.nonsing_inv_mul gram
      (isUnit_iff_ne_zero.mpr gram_positive.det_pos.ne')
  have gram_right_inverse : gram * gram⁻¹ = 1 :=
    Matrix.mul_nonsing_inv gram
      (isUnit_iff_ne_zero.mpr gram_positive.det_pos.ne')
  have gram_symmetric : gram.transpose = gram := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      gram_positive.isHermitian.eq
  have shape_symmetric : shapeDerivative.transpose = shapeDerivative := by
    rw [shape_identity]
    simp only [Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    abel
  have skew_symmetric : skew.transpose = -skew := by
    rw [record_identity]
    exact relative_motion_pairing_skew position velocity
  have forced := compatible_velocity_forced position position⁻¹ gram⁻¹
    velocity shapeDerivative skew position_inverse gram_inverse
    shape_identity (by simpa only [relativeMotionPairing] using record_identity)
  let coefficient := shapeLiftCoefficient gram⁻¹ shapeDerivative skew
  calc
    velocity.transpose * velocity =
        coefficient.transpose * gram * coefficient := by
      rw [forced]
      simp only [coefficient, Matrix.transpose_mul, Matrix.mul_assoc,
        ← gram_agreement]
    _ = ((1 / 2 : ℝ) • (shapeDerivative - skew)) * coefficient := by
      rw [lift_coefficient_transpose_mul_gram gram gram⁻¹
        shapeDerivative skew gram_right_inverse gram_symmetric
        shape_symmetric skew_symmetric]
    _ = (1 / 4 : ℝ) • ((shapeDerivative - skew) * gram⁻¹ *
        (shapeDerivative + skew)) := by
      dsimp [coefficient, shapeLiftCoefficient]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
      norm_num

/-- Differentiating the exact Gram identity twice identifies its
second derivative with the velocity and acceleration products. -/
theorem second_gram_derivative_of_motion
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (gram shapeDerivative secondDerivative position velocity acceleration :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_derivative : ∀ time ∈ interval,
      HasDerivWithinAt gram (shapeDerivative time) interval time)
    (shape_derivative : ∀ time ∈ interval,
      HasDerivWithinAt shapeDerivative (secondDerivative time) interval time)
    (position_derivative : ∀ time ∈ interval,
      HasDerivWithinAt position (velocity time) interval time)
    (velocity_derivative : ∀ time ∈ interval,
      HasDerivWithinAt velocity (acceleration time) interval time)
    (gram_agreement : Set.EqOn
      (fun time => (position time).transpose * position time) gram interval) :
    ∀ time ∈ interval,
      secondDerivative time =
        (acceleration time).transpose * position time +
        (velocity time).transpose * velocity time +
        (velocity time).transpose * velocity time +
        (position time).transpose * acceleration time := by
  have first_identity := shape_derivative_of_gram_motion interval unique
    gram shapeDerivative position velocity gram_derivative
    position_derivative gram_agreement
  intro time inside
  apply Matrix.ext
  intro row column
  have position_entries : ∀ i j,
      HasDerivWithinAt (fun t => position t i j)
        (velocity time i j) interval time := by
    intro i j
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (position_derivative time inside)) i)) j
  have velocity_entries : ∀ i j,
      HasDerivWithinAt (fun t => velocity t i j)
        (acceleration time i j) interval time := by
    intro i j
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (velocity_derivative time inside)) i)) j
  have product_derivative : HasDerivWithinAt
      (fun t => ∑ index : Fin dimension,
        (velocity t index row * position t index column +
        position t index row * velocity t index column))
      (∑ index : Fin dimension,
        ((acceleration time index row * position time index column +
          velocity time index row * velocity time index column) +
        (velocity time index row * velocity time index column +
          position time index row * acceleration time index column)))
      interval time := by
    apply HasDerivWithinAt.fun_sum
    intro index _
    exact ((velocity_entries index row).mul (position_entries index column)).add
      ((position_entries index row).mul (velocity_entries index column))
  have alternative : HasDerivWithinAt
      (fun t => shapeDerivative t row column)
      (((acceleration time).transpose * position time +
        (velocity time).transpose * velocity time +
        (velocity time).transpose * velocity time +
        (position time).transpose * acceleration time) row column)
      interval time := by
    have expanded : HasDerivWithinAt
        (fun t => ((velocity t).transpose * position t +
          (position t).transpose * velocity t) row column)
        (((acceleration time).transpose * position time +
          (velocity time).transpose * velocity time +
          (velocity time).transpose * velocity time +
          (position time).transpose * acceleration time) row column)
        interval time := by
      convert product_derivative using 1
      · funext t
        simp only [Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_add_distrib]
      · simp only [Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_add_distrib]
        abel
    apply expanded.congr_of_mem
    · intro t ht
      exact congrArg (fun matrix => matrix row column) (first_identity t ht)
    · exact inside
  have actual := (hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp (shape_derivative time inside)) row)) column
  exact (unique.uniqueDiffWithinAt inside).eq_deriv interval actual alternative

/-- The Jacobi acceleration and symmetric tide simplify the second
Gram derivative to twice the velocity Gram minus twice the tide form. -/
theorem jacobi_second_gram_algebra
    (position velocity acceleration tide secondDerivative :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (tide_symmetric : tide.transpose = tide)
    (jacobi : acceleration = -(tide * position))
    (second_identity : secondDerivative =
      acceleration.transpose * position + velocity.transpose * velocity +
        velocity.transpose * velocity + position.transpose * acceleration) :
    secondDerivative = (2 : ℝ) • (velocity.transpose * velocity) -
      (2 : ℝ) • (position.transpose * tide * position) := by
  rw [second_identity, jacobi]
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, tide_symmetric,
    Matrix.mul_assoc, neg_mul, mul_neg, two_smul]
  abel

/-- The manuscript's material formula is the congruence of the tide. -/
theorem material_tidal_form_algebra
    (position velocity gram shapeDerivative secondDerivative skew tide :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (velocity_term : velocity.transpose * velocity =
      (1 / 4 : ℝ) • ((shapeDerivative - skew) * gram⁻¹ *
        (shapeDerivative + skew)))
    (second_identity : secondDerivative =
      (2 : ℝ) • (velocity.transpose * velocity) -
        (2 : ℝ) • (position.transpose * tide * position)) :
    materialTidalForm gram⁻¹ shapeDerivative secondDerivative skew =
      position.transpose * tide * position := by
  dsimp [materialTidalForm]
  rw [← velocity_term, second_identity, smul_sub, smul_smul, smul_smul]
  norm_num

/-- The polynomial determinant of the generalized characteristic
matrix `λG-B`. Its roots retain their algebraic multiplicities. -/
noncomputable def materialPencilPolynomial
    (material gram : Matrix (Fin dimension) (Fin dimension) ℝ) :
    Polynomial ℝ :=
  ((Polynomial.X : Polynomial ℝ) • (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix gram -
    (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix material).det

/-- Congruence of the real characteristic matrices at every scalar. -/
theorem material_pencil_congruence
    (position tide gram material : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_agreement : position.transpose * position = gram)
    (material_agreement : position.transpose * tide * position = material)
    (value : ℝ) :
    value • gram - material =
      position.transpose * (value • (1 : Matrix (Fin dimension) (Fin dimension) ℝ) -
        tide) * position := by
  rw [← gram_agreement, ← material_agreement]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.mul_assoc]

/-- The congruence holds as a matrix identity over the polynomial ring. -/
theorem material_pencil_polynomial_matrix
    (position tide gram material : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_agreement : position.transpose * position = gram)
    (material_agreement : position.transpose * tide * position = material) :
    (Polynomial.X : Polynomial ℝ) • (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix gram -
        (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix material =
      ((Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix position).transpose *
        tide.charmatrix *
        (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix position := by
  have scalar_identity :
      Matrix.scalar (Fin dimension) (Polynomial.X : Polynomial ℝ) =
        (Polynomial.X : Polynomial ℝ) •
          (1 : Matrix (Fin dimension) (Fin dimension) (Polynomial ℝ)) :=
    (Matrix.smul_one_eq_diagonal _).symm
  rw [← gram_agreement, ← material_agreement]
  simp only [map_mul, Matrix.charmatrix, scalar_identity,
    RingHom.mapMatrix_apply, Matrix.transpose_map]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.mul_assoc]

/-- The generalized characteristic polynomial differs from the tide's
characteristic polynomial by the nonzero constant determinant of G. -/
theorem material_pencil_polynomial_eq
    (position tide gram material : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_agreement : position.transpose * position = gram)
    (material_agreement : position.transpose * tide * position = material) :
    materialPencilPolynomial material gram =
      Polynomial.C gram.det * tide.charpoly := by
  have determinant_gram : gram.det = position.det * position.det := by
    rw [← gram_agreement, Matrix.det_mul, Matrix.det_transpose]
  dsimp [materialPencilPolynomial]
  rw [material_pencil_polynomial_matrix position tide gram material
    gram_agreement material_agreement]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    ← RingHom.map_det]
  rw [determinant_gram, map_mul]
  change Polynomial.C position.det * tide.charpoly *
    Polynomial.C position.det =
    (Polynomial.C position.det * Polynomial.C position.det) * tide.charpoly
  ring

/-- Equality of full root multisets proves spectral equality including
the algebraic multiplicities of repeated generalized eigenvalues. -/
theorem material_pencil_roots_with_multiplicity
    (position tide gram material : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_positive : gram.PosDef)
    (gram_agreement : position.transpose * position = gram)
    (material_agreement : position.transpose * tide * position = material) :
    (materialPencilPolynomial material gram).roots = tide.charpoly.roots := by
  rw [material_pencil_polynomial_eq position tide gram material
    gram_agreement material_agreement]
  exact Polynomial.roots_C_mul tide.charpoly gram_positive.det_pos.ne'

/-- The manuscript writes `B-λG`; this is the same pencil with the
opposite matrix sign from the usual `λG-B` characteristic convention. -/
noncomputable def sourceMaterialPencilPolynomial
    (material gram : Matrix (Fin dimension) (Fin dimension) ℝ) :
    Polynomial ℝ :=
  ((Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix material -
    (Polynomial.X : Polynomial ℝ) •
      (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix gram).det

/-- The two sign conventions differ by the nonzero constant `(-1)^d`. -/
theorem source_material_pencil_sign
    (material gram : Matrix (Fin dimension) (Fin dimension) ℝ) :
    sourceMaterialPencilPolynomial material gram =
      Polynomial.C ((-1 : ℝ) ^ dimension) *
        materialPencilPolynomial material gram := by
  dsimp [sourceMaterialPencilPolynomial, materialPencilPolynomial]
  rw [show
    (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix material -
      (Polynomial.X : Polynomial ℝ) •
        (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix gram =
      -((Polynomial.X : Polynomial ℝ) •
        (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix gram -
        (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix material) by abel,
    Matrix.det_neg]
  simp only [Fintype.card_fin, map_pow, map_neg, map_one]

/-- The manuscript's sign convention preserves the same root multiset. -/
theorem source_material_pencil_roots
    (material gram : Matrix (Fin dimension) (Fin dimension) ℝ) :
    (sourceMaterialPencilPolynomial material gram).roots =
      (materialPencilPolynomial material gram).roots := by
  rw [source_material_pencil_sign]
  exact Polynomial.roots_C_mul _ (pow_ne_zero _ (by norm_num))

/-- For a real symmetric tide, its characteristic polynomial has all
`d` eigenvalues as real roots, counted with their algebraic multiplicity. -/
theorem symmetric_tide_characteristic_roots_card
    (tide : Matrix (Fin dimension) (Fin dimension) ℝ)
    (symmetric : tide.transpose = tide) :
    tide.charpoly.roots.card = dimension := by
  have hermitian : tide.IsHermitian := by
    simpa only [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using symmetric
  rw [hermitian.roots_charpoly_eq_eigenvalues, Multiset.card_map]
  simp

/-- The material pencil is symmetric when the tide is symmetric. -/
theorem material_tide_congruence_symmetric
    (position tide material : Matrix (Fin dimension) (Fin dimension) ℝ)
    (tide_symmetric : tide.transpose = tide)
    (material_agreement : position.transpose * tide * position = material) :
    material.transpose = material := by
  rw [← material_agreement]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    tide_symmetric, Matrix.mul_assoc]

/-- The material identity from the manuscript's C² Gram data and an
admitted Jacobi motion, with its actual constant skew record. -/
theorem material_tidal_form_of_compatible_motion
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram) :
    ∀ time ∈ interval,
      materialTidalForm (gram time)⁻¹
        (gramFirstDerivativeWithin interval gram time)
        (gramSecondDerivativeWithin interval gram time)
        (compatibleMotionSkewRecord initial_time motion).val =
      (motion.position time).transpose * motion.tide time * motion.position time := by
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval connected nontrivial
  obtain ⟨_, _, _, gram_derivative, shape_derivative⟩ :=
    canonical_gram_data_of_entrywise_C2 interval connected nontrivial gram gram_C2
  have first_identity := shape_derivative_of_gram_motion interval unique
    gram (gramFirstDerivativeWithin interval gram) motion.position motion.velocity
    gram_derivative motion.position_derivative motion.gram_agreement
  have second_identity := second_gram_derivative_of_motion interval unique
    gram (gramFirstDerivativeWithin interval gram)
    (gramSecondDerivativeWithin interval gram) motion.position motion.velocity
    (fun time => -(motion.tide time * motion.position time)) gram_derivative
    shape_derivative motion.position_derivative motion.velocity_derivative
    motion.gram_agreement
  intro time inside
  have skew_identity : (compatibleMotionSkewRecord initial_time motion).val =
      relativeMotionPairing (motion.position time) (motion.velocity time) :=
    congrArg Subtype.val (compatible_motion_skew_record_independent_time
      connected motion initial_time time initial_inside inside)
  have velocity_term := forced_velocity_gram_material_term
    (motion.position time) (motion.velocity time) (gram time)
    (gramFirstDerivativeWithin interval gram time)
    (compatibleMotionSkewRecord initial_time motion).val
    (gram_positive time inside) (motion.gram_agreement inside)
    (by rw [first_identity time inside]; abel) skew_identity
  have second_term := jacobi_second_gram_algebra
    (motion.position time) (motion.velocity time)
    (-(motion.tide time * motion.position time)) (motion.tide time)
    (gramSecondDerivativeWithin interval gram time)
    (motion.tide_symmetric time inside) rfl (second_identity time inside)
  exact material_tidal_form_algebra (motion.position time) (motion.velocity time)
    (gram time) (gramFirstDerivativeWithin interval gram time)
    (gramSecondDerivativeWithin interval gram time)
    (compatibleMotionSkewRecord initial_time motion).val (motion.tide time)
    velocity_term second_term

/-- PUB03 Proposition 4.1 under its source model: the material tide
form, symmetry, exact characteristic polynomial and root multiplicities. -/
theorem compatible_motion_material_pencil
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram) :
    let material : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => materialTidalForm (gram time)⁻¹
        (gramFirstDerivativeWithin interval gram time)
        (gramSecondDerivativeWithin interval gram time)
        (compatibleMotionSkewRecord initial_time motion).val
    ∀ time ∈ interval,
      material time = (motion.position time).transpose *
        motion.tide time * motion.position time ∧
      (material time).transpose = material time ∧
      materialPencilPolynomial (material time) (gram time) =
        Polynomial.C (gram time).det * (motion.tide time).charpoly ∧
      (materialPencilPolynomial (material time) (gram time)).roots =
        (motion.tide time).charpoly.roots := by
  intro material time inside
  have material_identity := material_tidal_form_of_compatible_motion
    interval connected nontrivial initial_time initial_inside gram
    gram_C2 gram_positive motion time inside
  refine ⟨material_identity, ?_, ?_, ?_⟩
  · exact material_tide_congruence_symmetric (motion.position time)
      (motion.tide time) (material time) (motion.tide_symmetric time inside)
      material_identity.symm
  · exact material_pencil_polynomial_eq (motion.position time)
      (motion.tide time) (gram time) (material time)
      (motion.gram_agreement inside) material_identity.symm
  · exact material_pencil_roots_with_multiplicity (motion.position time)
      (motion.tide time) (gram time) (material time) (gram_positive time inside)
      (motion.gram_agreement inside) material_identity.symm

end Continuance.TidalReconstruction
