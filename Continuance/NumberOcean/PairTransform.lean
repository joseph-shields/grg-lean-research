import Continuance.NumberOcean.AffineCentralizer

/-! # Unimodular pair transformations

Source: frozen PUB01 lines 254–259. Integer pairs represent numerator and
denominator; fractions require a nonzero transformed denominator. -/

namespace Continuance.NumberOcean

def integerPairTransform (a b c d : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (a * v.1 + b * v.2, c * v.1 + d * v.2)

def pairDeterminant (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

theorem pair_determinant_transform (a b c d : ℤ) (u v : ℤ × ℤ) :
    pairDeterminant (integerPairTransform a b c d u)
      (integerPairTransform a b c d v) =
      (a * d - b * c) * pairDeterminant u v := by
  dsimp [integerPairTransform, pairDeterminant]
  ring

theorem pair_gcd_transform (a b c d : ℤ) (v : ℤ × ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    Int.gcd (integerPairTransform a b c d v).1
      (integerPairTransform a b c d v).2 = Int.gcd v.1 v.2 := by
  let x := (integerPairTransform a b c d v).1
  let y := (integerPairTransform a b c d v).2
  have hx : x = a * v.1 + b * v.2 := rfl
  have hy : y = c * v.1 + d * v.2 := rfl
  have h1 : (Int.gcd v.1 v.2 : ℤ) ∣ x := by
    rw [hx]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left v.1 v.2) a)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right v.1 v.2) b)
  have h2 : (Int.gcd v.1 v.2 : ℤ) ∣ y := by
    rw [hy]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left v.1 v.2) c)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right v.1 v.2) d)
  have hforward : Int.gcd v.1 v.2 ∣ Int.gcd x y := by
    exact_mod_cast Int.dvd_coe_gcd h1 h2
  have hxp : (Int.gcd x y : ℤ) ∣ (a * d - b * c) * v.1 := by
    have h := dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) d)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) b)
    convert h using 1
    · rw [hx, hy]
      ring
  have hyq : (Int.gcd x y : ℤ) ∣ (a * d - b * c) * v.2 := by
    have h := dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) a)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) c)
    convert h using 1
    · rw [hx, hy]
      ring
  have hp : (Int.gcd x y : ℤ) ∣ v.1 := by
    rcases hdet with hd | hd
    · simpa [hd] using hxp
    · simpa [hd] using (dvd_neg.mpr hxp)
  have hq : (Int.gcd x y : ℤ) ∣ v.2 := by
    rcases hdet with hd | hd
    · simpa [hd] using hyq
    · simpa [hd] using (dvd_neg.mpr hyq)
  have hback : Int.gcd x y ∣ Int.gcd v.1 v.2 := by
    exact_mod_cast Int.dvd_coe_gcd hp hq
  exact Nat.dvd_antisymm hback hforward


def pairToVector (v : ℤ × ℤ) : Fin 2 → ℤ := ![v.1, v.2]
def vectorToPair (v : Fin 2 → ℤ) : ℤ × ℤ := (v 0, v 1)

theorem pair_matrix_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    vectorToPair (A.mulVec (pairToVector v)) =
      integerPairTransform (A 0 0) (A 0 1) (A 1 0) (A 1 1) v := by
  ext
  · simp [vectorToPair, pairToVector, integerPairTransform, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail]
  · simp [vectorToPair, pairToVector, integerPairTransform, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail]

theorem pair_matrix_det (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  exact Matrix.det_fin_two A


theorem integer_matrix_pair_gcd (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ)
    (hdet : A.det = 1 ∨ A.det = -1) :
    Int.gcd (vectorToPair (A.mulVec (pairToVector v))).1
      (vectorToPair (A.mulVec (pairToVector v))).2 = Int.gcd v.1 v.2 := by
  rw [pair_matrix_apply]
  apply pair_gcd_transform
  simpa only [pair_matrix_det] using hdet

theorem integer_matrix_pair_determinant (A : Matrix (Fin 2) (Fin 2) ℤ)
    (u v : ℤ × ℤ) :
    pairDeterminant (vectorToPair (A.mulVec (pairToVector u)))
      (vectorToPair (A.mulVec (pairToVector v))) =
      A.det * pairDeterminant u v := by
  rw [pair_matrix_apply, pair_matrix_apply, pair_matrix_det]
  exact pair_determinant_transform _ _ _ _ u v

theorem integer_matrix_preserves_primitive (A : Matrix (Fin 2) (Fin 2) ℤ)
    (v : ℤ × ℤ) (hdet : A.det = 1 ∨ A.det = -1)
    (hprim : Int.gcd v.1 v.2 = 1) :
    Int.gcd (vectorToPair (A.mulVec (pairToVector v))).1
      (vectorToPair (A.mulVec (pairToVector v))).2 = 1 := by
  rw [integer_matrix_pair_gcd A v hdet, hprim]

theorem integer_matrix_preserves_adjacent (A : Matrix (Fin 2) (Fin 2) ℤ)
    (u v : ℤ × ℤ) (hdet : A.det = 1 ∨ A.det = -1)
    (hadj : |pairDeterminant u v| = 1) :
    |pairDeterminant (vectorToPair (A.mulVec (pairToVector u)))
      (vectorToPair (A.mulVec (pairToVector v)))| = 1 := by
  rw [integer_matrix_pair_determinant, abs_mul]
  rcases hdet with h | h <;> simp [h, hadj]


def continuedFractionMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a, 1; 1, 0]

theorem continued_fraction_matrix_det (a : ℤ) :
    (continuedFractionMatrix a).det = -1 := by
  simp [continuedFractionMatrix, Matrix.det_fin_two]

def continuedFractionProduct (coefficients : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (coefficients.map continuedFractionMatrix).prod

theorem continued_fraction_product_det (coefficients : List ℤ) :
    (continuedFractionProduct coefficients).det = (-1 : ℤ) ^ coefficients.length := by
  induction coefficients with
  | nil => simp [continuedFractionProduct]
  | cons a tail ih =>
      simp only [continuedFractionProduct, List.map_cons, List.prod_cons,
        Matrix.det_mul, continued_fraction_matrix_det, List.length_cons] at *
      rw [ih]
      ring

theorem continued_fraction_n_plus_one_det (n : ℕ) (coefficients : Fin (n + 1) → ℤ) :
    (continuedFractionProduct (List.ofFn coefficients)).det = (-1 : ℤ) ^ (n + 1) := by
  rw [continued_fraction_product_det, List.length_ofFn]

def pairFraction (v : {v : ℤ × ℤ // v.2 ≠ 0}) : ℚ :=
  (v.val.1 : ℚ) / (v.val.2 : ℚ)

def transformedPairFraction (A : Matrix (Fin 2) (Fin 2) ℤ)
    (v : ℤ × ℤ)
    (hden : (vectorToPair (A.mulVec (pairToVector v))).2 ≠ 0) : ℚ :=
  pairFraction ⟨vectorToPair (A.mulVec (pairToVector v)), hden⟩

theorem pair_swap_changes_denominator :
    ((0, 1) : ℤ × ℤ).2 ≠ 0 ∧
      (vectorToPair ((continuedFractionMatrix 1).mulVec (pairToVector (0, 1)))).2 = 0 := by
  rw [pair_matrix_apply]
  norm_num [continuedFractionMatrix, integerPairTransform]

end Continuance.NumberOcean
