import Continuance.ScheduledRecovery.DecoderValidation

/-! Typed finite-input counterparts of the 13 source validation controls. -/

open Continuance.ScheduledRecovery

private def integer (value : ℤ) : SourceScalar := .integer value
private def boolean : SourceScalar := .boolean true

#eval decide (runRawDecoder boolean boolean boolean boolean [] [some boolean] =
  .invalid .invalidModulus)
#eval decide (runRawDecoder (integer 2) boolean boolean boolean [] [some boolean] =
  .invalid .invalidCoefficient)
#eval decide (runRawDecoder (integer 2) (integer 1) boolean boolean [] [some boolean] =
  .invalid .invalidBudget)
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) boolean [] [some boolean] =
  .invalid .invalidWorkCap)
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 4)
  [] [some boolean] = .invalid (.schedule .emptySchedule))
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 4)
  [integer (-1)] [] = .invalid (.schedule .invalidTime))
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 4)
  [boolean] [some (integer 0)] = .invalid (.schedule .invalidTime))
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 4)
  [integer 0, integer 0] [] = .invalid (.schedule .repeatedTime))
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 4)
  [integer 0] [some boolean, none] = .invalid .observationCount)
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 3)
  [integer 0] [some boolean] = .invalid .invalidObservation)
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 4)
  [integer 0] [some .other] = .invalid .invalidObservation)
#eval decide (runRawDecoder (integer 2) (integer 1) (integer (-1)) (integer 4)
  [integer 0] [some (integer 0)] = .invalid .invalidBudget)
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer (-1))
  [integer 0] [some (integer 0)] = .invalid .invalidWorkCap)

-- The same accepted request reaches the cap before the state scan.
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 3)
  [integer 0] [some (integer 0)] = .workLimit)
#eval decide (runRawDecoder (integer 2) (integer 1) (integer 0) (integer 4)
  [integer 0] [some (integer 0)] = .ambiguous)
