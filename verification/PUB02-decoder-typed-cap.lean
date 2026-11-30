import Continuance.ScheduledRecovery.DecoderSourceBridge

/-! Direct execution of the typed source-order decoder at the exact cap boundary. -/

open Continuance.ScheduledRecovery

-- One time-zero reading fixes a but leaves two possible f values modulo 2.
-- Three allowed states refuse the four-state search.
#eval decide (sourceCappedDecoder 2 1 (fun _ : Fin 1 => 0)
  (fun _ => some (0 : ZMod 2)) 0 3 = .workLimit)

-- At the exact four-state cap, the scan runs and reports the two fits.
#eval decide (sourceCappedDecoder 2 1 (fun _ : Fin 1 => 0)
  (fun _ => some (0 : ZMod 2)) 0 4 = .decision .ambiguous)
