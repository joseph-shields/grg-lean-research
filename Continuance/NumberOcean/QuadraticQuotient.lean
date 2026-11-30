import Continuance.NumberOcean.QuadraticCarrier
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# The polynomial quotient and its unique two-coordinate state

The quotient by X² - κX - 1 is identified with a quadratic algebra whose
coordinates are unique. Multiplication by the generator is exactly the
recurrence update; polynomial multiplication and coordinate multiplication
are connected by an algebra isomorphism.

Source: PUB01, the construction preceding Proposition 10 and Proposition 10.
-/

namespace Continuance.NumberOcean

noncomputable section

open Polynomial
open scoped QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- The monic relation defining the recurrence's polynomial quotient. -/
def quadraticPolynomial (coefficient : R) : R[X] :=
  X ^ 2 - C coefficient * X - 1

/-- A coordinate pair as an element of the quadratic algebra. -/
def carrierElement (coefficient : R) (state : R × R) : QuadraticAlgebra R 1 coefficient :=
  ⟨state.1, state.2⟩

/-- The quotient generator satisfies the defining recurrence relation. -/
theorem quotient_root_relation (coefficient : R) :
    let t := AdjoinRoot.root (quadraticPolynomial coefficient)
    t * t = (1 : R) • (1 : AdjoinRoot (quadraticPolynomial coefficient)) +
      coefficient • t := by
  dsimp
  have relation := AdjoinRoot.eval₂_root (quadraticPolynomial coefficient)
  change Polynomial.eval₂ (AdjoinRoot.of (quadraticPolynomial coefficient))
    (AdjoinRoot.root (quadraticPolynomial coefficient))
    (X ^ 2 - C coefficient * X - 1) = 0 at relation
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_one] at relation
  simp only [Algebra.smul_def, map_one, one_mul]
  rw [AdjoinRoot.algebraMap_eq]
  linear_combination relation

/-- Send the quotient generator to the distinguished quadratic-algebra element. -/
noncomputable def quotientToCarrier (coefficient : R) :
    AdjoinRoot (quadraticPolynomial coefficient) →ₐ[R] QuadraticAlgebra R 1 coefficient :=
  AdjoinRoot.liftAlgHom (quadraticPolynomial coefficient)
    (Algebra.ofId R (QuadraticAlgebra R 1 coefficient)) QuadraticAlgebra.omega (by
      apply QuadraticAlgebra.ext <;>
        simp [quadraticPolynomial, pow_two])

/-- Send the distinguished quadratic-algebra element back to the quotient generator. -/
noncomputable def carrierToQuotient (coefficient : R) :
    QuadraticAlgebra R 1 coefficient →ₐ[R] AdjoinRoot (quadraticPolynomial coefficient) :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root (quadraticPolynomial coefficient),
    quotient_root_relation coefficient⟩

@[simp] theorem quotient_to_carrier_root (coefficient : R) :
    quotientToCarrier coefficient (AdjoinRoot.root (quadraticPolynomial coefficient)) =
      QuadraticAlgebra.omega := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem carrier_to_quotient_generator (coefficient : R) :
    carrierToQuotient coefficient QuadraticAlgebra.omega =
      AdjoinRoot.root (quadraticPolynomial coefficient) := by
  simp [carrierToQuotient, QuadraticAlgebra.lift]

/-- The two constructions are isomorphic as algebras, not merely as sets. -/
noncomputable def quadraticQuotientEquiv (coefficient : R) :
    AdjoinRoot (quadraticPolynomial coefficient) ≃ₐ[R] QuadraticAlgebra R 1 coefficient :=
  AlgEquiv.ofAlgHom (quotientToCarrier coefficient) (carrierToQuotient coefficient)
    (by
      apply QuadraticAlgebra.algHom_ext
      simp)
    (by
      apply AdjoinRoot.algHom_ext
      simp)

/-- The unique coefficient pair of a quotient element. -/
noncomputable def quotientCoordinates (coefficient : R) :
    AdjoinRoot (quadraticPolynomial coefficient) ≃ R × R :=
  (quadraticQuotientEquiv coefficient).toEquiv.trans (QuadraticAlgebra.equivProd 1 coefficient)

/-- Each quotient element has exactly one two-coordinate representative. -/
theorem quotient_normal_form_exists_unique (coefficient : R)
    (element : AdjoinRoot (quadraticPolynomial coefficient)) :
    ∃! state : R × R, carrierToQuotient coefficient (carrierElement coefficient state) = element := by
  refine ⟨quotientCoordinates coefficient element, ?_, ?_⟩
  · exact (quadraticQuotientEquiv coefficient).symm_apply_apply element
  · intro state equality
    apply (quotientCoordinates coefficient).symm.injective
    exact equality.trans ((quadraticQuotientEquiv coefficient).symm_apply_apply element).symm

/-- The coordinate representative is the ordinary constant-plus-linear expression. -/
theorem quotient_coordinate_expression (coefficient : R) (state : R × R) :
    carrierToQuotient coefficient (carrierElement coefficient state) =
      algebraMap R (AdjoinRoot (quadraticPolynomial coefficient)) state.1 +
        algebraMap R (AdjoinRoot (quadraticPolynomial coefficient)) state.2 *
          AdjoinRoot.root (quadraticPolynomial coefficient) := by
  simp [carrierToQuotient, carrierElement, QuadraticAlgebra.lift, Algebra.smul_def]

/-- The exact product of two coefficient pairs. -/
theorem carrier_multiplication (coefficient : R) (first second : R × R) :
    carrierElement coefficient first * carrierElement coefficient second =
      carrierElement coefficient
        (first.1 * second.1 + first.2 * second.2,
         first.1 * second.2 + first.2 * second.1 + coefficient * first.2 * second.2) := by
  apply QuadraticAlgebra.ext <;> simp [carrierElement]

/-- The coefficient multiplication law also holds in the actual polynomial quotient. -/
theorem quotient_coordinate_multiplication (coefficient : R) (first second : R × R) :
    carrierToQuotient coefficient (carrierElement coefficient first) *
        carrierToQuotient coefficient (carrierElement coefficient second) =
      carrierToQuotient coefficient (carrierElement coefficient
        (first.1 * second.1 + first.2 * second.2,
         first.1 * second.2 + first.2 * second.1 + coefficient * first.2 * second.2)) := by
  rw [← map_mul, carrier_multiplication]

/-- Multiplication by the generator is exactly the recurrence update. -/
theorem generator_multiplication_is_update (coefficient : R) (state : R × R) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R 1 coefficient) *
        carrierElement coefficient state =
      carrierElement coefficient (advance coefficient state) := by
  simp [carrierElement, advance]

/-- The same recurrence update holds inside the actual polynomial quotient. -/
theorem quotient_generator_is_update (coefficient : R) (state : R × R) :
    AdjoinRoot.root (quadraticPolynomial coefficient) *
        carrierToQuotient coefficient (carrierElement coefficient state) =
      carrierToQuotient coefficient (carrierElement coefficient (advance coefficient state)) := by
  rw [← carrier_to_quotient_generator coefficient, ← map_mul,
    generator_multiplication_is_update]

/-- The manuscript's operator-power identity, evaluated at an arbitrary state. -/
theorem recurrence_operator_power (coefficient : R) (state : R × R) (n : ℕ) :
    (advance coefficient)^[n + 1] state =
      (recurrenceCoefficient coefficient (n + 1) * (advance coefficient state).1 +
         recurrenceCoefficient coefficient n * state.1,
       recurrenceCoefficient coefficient (n + 1) * (advance coefficient state).2 +
         recurrenceCoefficient coefficient n * state.2) := by
  rw [repeated_continuation]
  apply Prod.ext
  · dsimp [advance]
    ring
  · dsimp [advance]
    rw [recurrenceCoefficient]
    ring

/-- The actual two-by-two successor determinant is the oriented-area polynomial. -/
theorem successor_matrix_determinant (coefficient : R) (state : R × R) :
    Matrix.det !![state.1, (advance coefficient state).1;
                   state.2, (advance coefficient state).2] =
      orientedArea coefficient state := by
  rw [Matrix.det_fin_two_of]
  exact successor_determinant coefficient state

/-- The update matrix has determinant minus one. -/
theorem recurrence_matrix_determinant (coefficient : R) :
    Matrix.det !![(0 : R), 1; 1, coefficient] = -1 := by
  simp [Matrix.det_fin_two_of]

/-- The quotient generator has the explicit inverse t minus the coefficient. -/
theorem quotient_generator_inverse (coefficient : R) :
    let t := AdjoinRoot.root (quadraticPolynomial coefficient)
    t * (t - algebraMap R (AdjoinRoot (quadraticPolynomial coefficient)) coefficient) = 1 := by
  dsimp
  have relation := quotient_root_relation coefficient
  dsimp at relation
  simp only [Algebra.smul_def, map_one, one_mul, AdjoinRoot.algebraMap_eq] at relation
  linear_combination relation

/-- Over the manuscript's integer coefficients, the defining quadratic is monic. -/
theorem quadraticPolynomial_monic_int (coefficient : ℤ) :
    (quadraticPolynomial coefficient).Monic := by
  unfold quadraticPolynomial
  monicity <;> norm_num

/-- Its degree is exactly two, independently of the recurrence coefficient. -/
theorem quadraticPolynomial_degree_int (coefficient : ℤ) :
    (quadraticPolynomial coefficient).natDegree = 2 := by
  unfold quadraticPolynomial
  compute_degree <;> norm_num

/-- A nonzero multiple of the monic defining polynomial cannot have degree below two. -/
theorem quadratic_multiple_degree_at_least_two (coefficient : ℤ)
    (multiplier : ℤ[X]) (hnonzero : multiplier ≠ 0) :
    2 ≤ (multiplier * quadraticPolynomial coefficient).natDegree := by
  have hm := quadraticPolynomial_monic_int coefficient
  rw [mul_comm, hm.natDegree_mul' hnonzero, quadraticPolynomial_degree_int]
  omega

end

end Continuance.NumberOcean
