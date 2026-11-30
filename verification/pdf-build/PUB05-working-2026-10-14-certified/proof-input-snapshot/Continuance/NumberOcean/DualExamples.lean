import Continuance.NumberOcean.DualModular

/-!
# The manuscript's successful and degenerate modular examples

Closed arithmetic is checked by Lean's ordinary decision procedure, without
native-computation axioms. The recovery and fibre assertions are instances
of the universal theorems, not enumeration of every input pair.

Source: PUB01, examples following Theorem 11.
-/

namespace Continuance.NumberOcean

/-- Ten is a root of the Fibonacci carrier relation modulo eighty-nine. -/
theorem modulo89_root : (10 : ZMod 89) ^ 2 = (1 : ZMod 89) * 10 + 1 := by
  decide

/-- The complementary root is eighty. -/
theorem modulo89_complement : (1 : ZMod 89) - 10 = 80 := by
  decide

/-- Fourteen is the inverse of the difference between the two roots. -/
theorem modulo89_gap_inverse : (14 : ZMod 89) * (80 - 10) = 1 := by
  decide

/-- The two readings distinguish every coefficient pair modulo eighty-nine. -/
theorem modulo89_joint_injective : Function.Injective (jointReading (10 : ZMod 89) 80) := by
  rw [joint_reading_injective_iff_gcd]
  decide

/-- Every attained pair of readings has one preimage modulo eighty-nine. -/
theorem modulo89_fibre_card (state : ZMod 89 × ZMod 89) :
    Nat.card {candidate | jointReading (10 : ZMod 89) 80 candidate =
      jointReading (10 : ZMod 89) 80 state} = 1 := by
  rw [joint_reading_fibre_card]
  decide

/-- The explicit manuscript inverse recovers all pairs, using the multiplier fourteen. -/
theorem modulo89_explicit_inverse (state : ZMod 89 × ZMod 89) :
    let readings := jointReading (10 : ZMod 89) 80 state
    (readings.1 - 10 * (14 * (readings.2 - readings.1)),
     14 * (readings.2 - readings.1)) = state := by
  dsimp
  apply Prod.ext
  · exact dual_readings_recover_first 10 80 14 modulo89_gap_inverse state
  · exact dual_readings_recover_second 10 80 14 modulo89_gap_inverse state

/-- Three is a root modulo five. -/
theorem modulo5_root : (3 : ZMod 5) ^ 2 = (1 : ZMod 5) * 3 + 1 := by
  decide

/-- The complementary root repeats the same residue modulo five. -/
theorem modulo5_complement : (1 : ZMod 5) - 3 = 3 := by
  decide

/-- Every attained pair of repeated readings has five preimages. -/
theorem modulo5_fibre_card (state : ZMod 5 × ZMod 5) :
    Nat.card {candidate | jointReading (3 : ZMod 5) 3 candidate =
      jointReading (3 : ZMod 5) 3 state} = 5 := by
  rw [joint_reading_fibre_card]
  decide

/-- Repeating the same root fails to recover the whole pair. -/
theorem modulo5_joint_not_injective : ¬ Function.Injective (jointReading (3 : ZMod 5) 3) := by
  rw [joint_reading_injective_iff_gcd]
  decide

/-- Retaining the second coordinate still recovers every state modulo five. -/
theorem modulo5_retained_recovery (state : ZMod 5 × ZMod 5) :
    restoreCoordinates (3 : ZMod 5) (retainedCoordinates 3 state) = state :=
  restore_retained_coordinates 3 state

end Continuance.NumberOcean
