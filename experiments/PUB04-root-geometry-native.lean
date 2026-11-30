import Continuance.SourcePairFiltering.ClassInverse

/-!
# Exact PUB04 doubled-coordinate root data

Generated from `sources/PUB04/data/roots_doubled.csv` (SHA-256
`fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`).
EXPERIMENT STATUS: `native_decide` compiles these exact integer checks but
introduces native-evaluation axioms rejected by the package axiom audit.
Kernel `decide` attempts reached recursion limits and exceeded 5 GiB RAM.
This file is deliberately outside the verified Lean library. No formal
root-geometry certificate is claimed from it.
-/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def rootBlock0 : Array (Array ℤ) := #[
  #[-2, -2, 0, 0, 0, 0, 0, 0],
  #[-2, 2, 0, 0, 0, 0, 0, 0],
  #[2, -2, 0, 0, 0, 0, 0, 0],
  #[2, 2, 0, 0, 0, 0, 0, 0],
  #[-2, 0, -2, 0, 0, 0, 0, 0],
  #[-2, 0, 2, 0, 0, 0, 0, 0],
  #[2, 0, -2, 0, 0, 0, 0, 0],
  #[2, 0, 2, 0, 0, 0, 0, 0],
  #[-2, 0, 0, -2, 0, 0, 0, 0],
  #[-2, 0, 0, 2, 0, 0, 0, 0],
  #[2, 0, 0, -2, 0, 0, 0, 0],
  #[2, 0, 0, 2, 0, 0, 0, 0],
  #[-2, 0, 0, 0, -2, 0, 0, 0],
  #[-2, 0, 0, 0, 2, 0, 0, 0],
  #[2, 0, 0, 0, -2, 0, 0, 0],
  #[2, 0, 0, 0, 2, 0, 0, 0]
]

private def rootBlock1 : Array (Array ℤ) := #[
  #[-2, 0, 0, 0, 0, -2, 0, 0],
  #[-2, 0, 0, 0, 0, 2, 0, 0],
  #[2, 0, 0, 0, 0, -2, 0, 0],
  #[2, 0, 0, 0, 0, 2, 0, 0],
  #[-2, 0, 0, 0, 0, 0, -2, 0],
  #[-2, 0, 0, 0, 0, 0, 2, 0],
  #[2, 0, 0, 0, 0, 0, -2, 0],
  #[2, 0, 0, 0, 0, 0, 2, 0],
  #[-2, 0, 0, 0, 0, 0, 0, -2],
  #[-2, 0, 0, 0, 0, 0, 0, 2],
  #[2, 0, 0, 0, 0, 0, 0, -2],
  #[2, 0, 0, 0, 0, 0, 0, 2],
  #[0, -2, -2, 0, 0, 0, 0, 0],
  #[0, -2, 2, 0, 0, 0, 0, 0],
  #[0, 2, -2, 0, 0, 0, 0, 0],
  #[0, 2, 2, 0, 0, 0, 0, 0]
]

private def rootBlock2 : Array (Array ℤ) := #[
  #[0, -2, 0, -2, 0, 0, 0, 0],
  #[0, -2, 0, 2, 0, 0, 0, 0],
  #[0, 2, 0, -2, 0, 0, 0, 0],
  #[0, 2, 0, 2, 0, 0, 0, 0],
  #[0, -2, 0, 0, -2, 0, 0, 0],
  #[0, -2, 0, 0, 2, 0, 0, 0],
  #[0, 2, 0, 0, -2, 0, 0, 0],
  #[0, 2, 0, 0, 2, 0, 0, 0],
  #[0, -2, 0, 0, 0, -2, 0, 0],
  #[0, -2, 0, 0, 0, 2, 0, 0],
  #[0, 2, 0, 0, 0, -2, 0, 0],
  #[0, 2, 0, 0, 0, 2, 0, 0],
  #[0, -2, 0, 0, 0, 0, -2, 0],
  #[0, -2, 0, 0, 0, 0, 2, 0],
  #[0, 2, 0, 0, 0, 0, -2, 0],
  #[0, 2, 0, 0, 0, 0, 2, 0]
]

private def rootBlock3 : Array (Array ℤ) := #[
  #[0, -2, 0, 0, 0, 0, 0, -2],
  #[0, -2, 0, 0, 0, 0, 0, 2],
  #[0, 2, 0, 0, 0, 0, 0, -2],
  #[0, 2, 0, 0, 0, 0, 0, 2],
  #[0, 0, -2, -2, 0, 0, 0, 0],
  #[0, 0, -2, 2, 0, 0, 0, 0],
  #[0, 0, 2, -2, 0, 0, 0, 0],
  #[0, 0, 2, 2, 0, 0, 0, 0],
  #[0, 0, -2, 0, -2, 0, 0, 0],
  #[0, 0, -2, 0, 2, 0, 0, 0],
  #[0, 0, 2, 0, -2, 0, 0, 0],
  #[0, 0, 2, 0, 2, 0, 0, 0],
  #[0, 0, -2, 0, 0, -2, 0, 0],
  #[0, 0, -2, 0, 0, 2, 0, 0],
  #[0, 0, 2, 0, 0, -2, 0, 0],
  #[0, 0, 2, 0, 0, 2, 0, 0]
]

private def rootBlock4 : Array (Array ℤ) := #[
  #[0, 0, -2, 0, 0, 0, -2, 0],
  #[0, 0, -2, 0, 0, 0, 2, 0],
  #[0, 0, 2, 0, 0, 0, -2, 0],
  #[0, 0, 2, 0, 0, 0, 2, 0],
  #[0, 0, -2, 0, 0, 0, 0, -2],
  #[0, 0, -2, 0, 0, 0, 0, 2],
  #[0, 0, 2, 0, 0, 0, 0, -2],
  #[0, 0, 2, 0, 0, 0, 0, 2],
  #[0, 0, 0, -2, -2, 0, 0, 0],
  #[0, 0, 0, -2, 2, 0, 0, 0],
  #[0, 0, 0, 2, -2, 0, 0, 0],
  #[0, 0, 0, 2, 2, 0, 0, 0],
  #[0, 0, 0, -2, 0, -2, 0, 0],
  #[0, 0, 0, -2, 0, 2, 0, 0],
  #[0, 0, 0, 2, 0, -2, 0, 0],
  #[0, 0, 0, 2, 0, 2, 0, 0]
]

private def rootBlock5 : Array (Array ℤ) := #[
  #[0, 0, 0, -2, 0, 0, -2, 0],
  #[0, 0, 0, -2, 0, 0, 2, 0],
  #[0, 0, 0, 2, 0, 0, -2, 0],
  #[0, 0, 0, 2, 0, 0, 2, 0],
  #[0, 0, 0, -2, 0, 0, 0, -2],
  #[0, 0, 0, -2, 0, 0, 0, 2],
  #[0, 0, 0, 2, 0, 0, 0, -2],
  #[0, 0, 0, 2, 0, 0, 0, 2],
  #[0, 0, 0, 0, -2, -2, 0, 0],
  #[0, 0, 0, 0, -2, 2, 0, 0],
  #[0, 0, 0, 0, 2, -2, 0, 0],
  #[0, 0, 0, 0, 2, 2, 0, 0],
  #[0, 0, 0, 0, -2, 0, -2, 0],
  #[0, 0, 0, 0, -2, 0, 2, 0],
  #[0, 0, 0, 0, 2, 0, -2, 0],
  #[0, 0, 0, 0, 2, 0, 2, 0]
]

private def rootBlock6 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, -2, 0, 0, -2],
  #[0, 0, 0, 0, -2, 0, 0, 2],
  #[0, 0, 0, 0, 2, 0, 0, -2],
  #[0, 0, 0, 0, 2, 0, 0, 2],
  #[0, 0, 0, 0, 0, -2, -2, 0],
  #[0, 0, 0, 0, 0, -2, 2, 0],
  #[0, 0, 0, 0, 0, 2, -2, 0],
  #[0, 0, 0, 0, 0, 2, 2, 0],
  #[0, 0, 0, 0, 0, -2, 0, -2],
  #[0, 0, 0, 0, 0, -2, 0, 2],
  #[0, 0, 0, 0, 0, 2, 0, -2],
  #[0, 0, 0, 0, 0, 2, 0, 2],
  #[0, 0, 0, 0, 0, 0, -2, -2],
  #[0, 0, 0, 0, 0, 0, -2, 2],
  #[0, 0, 0, 0, 0, 0, 2, -2],
  #[0, 0, 0, 0, 0, 0, 2, 2]
]

private def rootBlock7 : Array (Array ℤ) := #[
  #[-1, -1, -1, -1, -1, -1, -1, -1],
  #[-1, -1, -1, -1, -1, -1, 1, 1],
  #[-1, -1, -1, -1, -1, 1, -1, 1],
  #[-1, -1, -1, -1, -1, 1, 1, -1],
  #[-1, -1, -1, -1, 1, -1, -1, 1],
  #[-1, -1, -1, -1, 1, -1, 1, -1],
  #[-1, -1, -1, -1, 1, 1, -1, -1],
  #[-1, -1, -1, -1, 1, 1, 1, 1],
  #[-1, -1, -1, 1, -1, -1, -1, 1],
  #[-1, -1, -1, 1, -1, -1, 1, -1],
  #[-1, -1, -1, 1, -1, 1, -1, -1],
  #[-1, -1, -1, 1, -1, 1, 1, 1],
  #[-1, -1, -1, 1, 1, -1, -1, -1],
  #[-1, -1, -1, 1, 1, -1, 1, 1],
  #[-1, -1, -1, 1, 1, 1, -1, 1],
  #[-1, -1, -1, 1, 1, 1, 1, -1]
]

private def rootBlock8 : Array (Array ℤ) := #[
  #[-1, -1, 1, -1, -1, -1, -1, 1],
  #[-1, -1, 1, -1, -1, -1, 1, -1],
  #[-1, -1, 1, -1, -1, 1, -1, -1],
  #[-1, -1, 1, -1, -1, 1, 1, 1],
  #[-1, -1, 1, -1, 1, -1, -1, -1],
  #[-1, -1, 1, -1, 1, -1, 1, 1],
  #[-1, -1, 1, -1, 1, 1, -1, 1],
  #[-1, -1, 1, -1, 1, 1, 1, -1],
  #[-1, -1, 1, 1, -1, -1, -1, -1],
  #[-1, -1, 1, 1, -1, -1, 1, 1],
  #[-1, -1, 1, 1, -1, 1, -1, 1],
  #[-1, -1, 1, 1, -1, 1, 1, -1],
  #[-1, -1, 1, 1, 1, -1, -1, 1],
  #[-1, -1, 1, 1, 1, -1, 1, -1],
  #[-1, -1, 1, 1, 1, 1, -1, -1],
  #[-1, -1, 1, 1, 1, 1, 1, 1]
]

private def rootBlock9 : Array (Array ℤ) := #[
  #[-1, 1, -1, -1, -1, -1, -1, 1],
  #[-1, 1, -1, -1, -1, -1, 1, -1],
  #[-1, 1, -1, -1, -1, 1, -1, -1],
  #[-1, 1, -1, -1, -1, 1, 1, 1],
  #[-1, 1, -1, -1, 1, -1, -1, -1],
  #[-1, 1, -1, -1, 1, -1, 1, 1],
  #[-1, 1, -1, -1, 1, 1, -1, 1],
  #[-1, 1, -1, -1, 1, 1, 1, -1],
  #[-1, 1, -1, 1, -1, -1, -1, -1],
  #[-1, 1, -1, 1, -1, -1, 1, 1],
  #[-1, 1, -1, 1, -1, 1, -1, 1],
  #[-1, 1, -1, 1, -1, 1, 1, -1],
  #[-1, 1, -1, 1, 1, -1, -1, 1],
  #[-1, 1, -1, 1, 1, -1, 1, -1],
  #[-1, 1, -1, 1, 1, 1, -1, -1],
  #[-1, 1, -1, 1, 1, 1, 1, 1]
]

private def rootBlock10 : Array (Array ℤ) := #[
  #[-1, 1, 1, -1, -1, -1, -1, -1],
  #[-1, 1, 1, -1, -1, -1, 1, 1],
  #[-1, 1, 1, -1, -1, 1, -1, 1],
  #[-1, 1, 1, -1, -1, 1, 1, -1],
  #[-1, 1, 1, -1, 1, -1, -1, 1],
  #[-1, 1, 1, -1, 1, -1, 1, -1],
  #[-1, 1, 1, -1, 1, 1, -1, -1],
  #[-1, 1, 1, -1, 1, 1, 1, 1],
  #[-1, 1, 1, 1, -1, -1, -1, 1],
  #[-1, 1, 1, 1, -1, -1, 1, -1],
  #[-1, 1, 1, 1, -1, 1, -1, -1],
  #[-1, 1, 1, 1, -1, 1, 1, 1],
  #[-1, 1, 1, 1, 1, -1, -1, -1],
  #[-1, 1, 1, 1, 1, -1, 1, 1],
  #[-1, 1, 1, 1, 1, 1, -1, 1],
  #[-1, 1, 1, 1, 1, 1, 1, -1]
]

private def rootBlock11 : Array (Array ℤ) := #[
  #[1, -1, -1, -1, -1, -1, -1, 1],
  #[1, -1, -1, -1, -1, -1, 1, -1],
  #[1, -1, -1, -1, -1, 1, -1, -1],
  #[1, -1, -1, -1, -1, 1, 1, 1],
  #[1, -1, -1, -1, 1, -1, -1, -1],
  #[1, -1, -1, -1, 1, -1, 1, 1],
  #[1, -1, -1, -1, 1, 1, -1, 1],
  #[1, -1, -1, -1, 1, 1, 1, -1],
  #[1, -1, -1, 1, -1, -1, -1, -1],
  #[1, -1, -1, 1, -1, -1, 1, 1],
  #[1, -1, -1, 1, -1, 1, -1, 1],
  #[1, -1, -1, 1, -1, 1, 1, -1],
  #[1, -1, -1, 1, 1, -1, -1, 1],
  #[1, -1, -1, 1, 1, -1, 1, -1],
  #[1, -1, -1, 1, 1, 1, -1, -1],
  #[1, -1, -1, 1, 1, 1, 1, 1]
]

private def rootBlock12 : Array (Array ℤ) := #[
  #[1, -1, 1, -1, -1, -1, -1, -1],
  #[1, -1, 1, -1, -1, -1, 1, 1],
  #[1, -1, 1, -1, -1, 1, -1, 1],
  #[1, -1, 1, -1, -1, 1, 1, -1],
  #[1, -1, 1, -1, 1, -1, -1, 1],
  #[1, -1, 1, -1, 1, -1, 1, -1],
  #[1, -1, 1, -1, 1, 1, -1, -1],
  #[1, -1, 1, -1, 1, 1, 1, 1],
  #[1, -1, 1, 1, -1, -1, -1, 1],
  #[1, -1, 1, 1, -1, -1, 1, -1],
  #[1, -1, 1, 1, -1, 1, -1, -1],
  #[1, -1, 1, 1, -1, 1, 1, 1],
  #[1, -1, 1, 1, 1, -1, -1, -1],
  #[1, -1, 1, 1, 1, -1, 1, 1],
  #[1, -1, 1, 1, 1, 1, -1, 1],
  #[1, -1, 1, 1, 1, 1, 1, -1]
]

private def rootBlock13 : Array (Array ℤ) := #[
  #[1, 1, -1, -1, -1, -1, -1, -1],
  #[1, 1, -1, -1, -1, -1, 1, 1],
  #[1, 1, -1, -1, -1, 1, -1, 1],
  #[1, 1, -1, -1, -1, 1, 1, -1],
  #[1, 1, -1, -1, 1, -1, -1, 1],
  #[1, 1, -1, -1, 1, -1, 1, -1],
  #[1, 1, -1, -1, 1, 1, -1, -1],
  #[1, 1, -1, -1, 1, 1, 1, 1],
  #[1, 1, -1, 1, -1, -1, -1, 1],
  #[1, 1, -1, 1, -1, -1, 1, -1],
  #[1, 1, -1, 1, -1, 1, -1, -1],
  #[1, 1, -1, 1, -1, 1, 1, 1],
  #[1, 1, -1, 1, 1, -1, -1, -1],
  #[1, 1, -1, 1, 1, -1, 1, 1],
  #[1, 1, -1, 1, 1, 1, -1, 1],
  #[1, 1, -1, 1, 1, 1, 1, -1]
]

private def rootBlock14 : Array (Array ℤ) := #[
  #[1, 1, 1, -1, -1, -1, -1, 1],
  #[1, 1, 1, -1, -1, -1, 1, -1],
  #[1, 1, 1, -1, -1, 1, -1, -1],
  #[1, 1, 1, -1, -1, 1, 1, 1],
  #[1, 1, 1, -1, 1, -1, -1, -1],
  #[1, 1, 1, -1, 1, -1, 1, 1],
  #[1, 1, 1, -1, 1, 1, -1, 1],
  #[1, 1, 1, -1, 1, 1, 1, -1],
  #[1, 1, 1, 1, -1, -1, -1, -1],
  #[1, 1, 1, 1, -1, -1, 1, 1],
  #[1, 1, 1, 1, -1, 1, -1, 1],
  #[1, 1, 1, 1, -1, 1, 1, -1],
  #[1, 1, 1, 1, 1, -1, -1, 1],
  #[1, 1, 1, 1, 1, -1, 1, -1],
  #[1, 1, 1, 1, 1, 1, -1, -1],
  #[1, 1, 1, 1, 1, 1, 1, 1]
]

/-- The 240 doubled E8 roots in the source data order. -/
def rootCoordinateData : Array (Array ℤ) :=
  rootBlock0 ++ rootBlock1 ++ rootBlock2 ++ rootBlock3 ++ rootBlock4 ++ rootBlock5 ++ rootBlock6 ++ rootBlock7 ++ rootBlock8 ++ rootBlock9 ++ rootBlock10 ++ rootBlock11 ++ rootBlock12 ++ rootBlock13 ++ rootBlock14

def rootCoordinates (i : Fin 240) (k : Fin 8) : ℤ :=
  (rootCoordinateData[i.val]!).getD k.val 0

/-- Exact doubled-coordinate inner product. -/
def rootDot (i j : Fin 240) : ℤ :=
  ∑ k : Fin 8, rootCoordinates i k * rootCoordinates j k

/-- Relation indices 0,1,2,3,4 correspond to inner products
2,1,0,-1,-2 respectively. -/
def rootRelation (i j : Fin 240) : Fin 5 :=
  if rootDot i j = 8 then 0 else
  if rootDot i j = 4 then 1 else
  if rootDot i j = 0 then 2 else
  if rootDot i j = -4 then 3 else 4

/-- Every pair has one of the five root inner products. -/
theorem root_dot_allowed :
    ∀ i j : Fin 240, rootDot i j = 8 ∨ rootDot i j = 4 ∨
      rootDot i j = 0 ∨ rootDot i j = -4 ∨ rootDot i j = -8 := by
  native_decide

/-- Every listed coordinate vector has the doubled root norm eight. -/
theorem root_norm_eight : ∀ i : Fin 240, rootDot i i = 8 := by
  native_decide

/-- Doubled integral roots have two nonzero ±2 entries. -/
def IsDoubledIntegralRoot (i : Fin 240) : Prop :=
  (∀ k : Fin 8, rootCoordinates i k = 0 ∨
    rootCoordinates i k = 2 ∨ rootCoordinates i k = -2) ∧
  (∑ k : Fin 8, if rootCoordinates i k = 0 then 0 else 1) = 2

/-- Doubled half-integral roots have ±1 entries and even negative parity. -/
def IsDoubledHalfRoot (i : Fin 240) : Prop :=
  (∀ k : Fin 8, rootCoordinates i k = 1 ∨
    rootCoordinates i k = -1) ∧
  (∑ k : Fin 8, if rootCoordinates i k = -1 then 1 else 0) % 2 = 0

instance (i : Fin 240) : Decidable (IsDoubledIntegralRoot i) := by
  unfold IsDoubledIntegralRoot
  infer_instance

instance (i : Fin 240) : Decidable (IsDoubledHalfRoot i) := by
  unfold IsDoubledHalfRoot
  infer_instance

/-- Every supplied row has exactly one of the two E8 root forms. -/
theorem root_rows_have_e8_form :
    ∀ i : Fin 240, IsDoubledIntegralRoot i ∨ IsDoubledHalfRoot i := by
  native_decide

theorem root_integral_form_count :
    (Finset.univ.filter IsDoubledIntegralRoot).card = 112 := by
  native_decide

theorem root_half_form_count :
    (Finset.univ.filter IsDoubledHalfRoot).card = 128 := by
  native_decide

/-- The 240 source rows are pairwise distinct. -/
theorem root_coordinates_pointwise_injective :
    ∀ i j : Fin 240,
      (∀ k : Fin 8, rootCoordinates i k = rootCoordinates j k) → i = j := by
  native_decide

theorem root_coordinates_injective :
    Function.Injective rootCoordinates := by
  intro i j h
  exact root_coordinates_pointwise_injective i j (fun k => congrFun h k)

/-- The diagonal is exactly relation class zero (inner product two). -/
theorem root_relation_zero_iff_same :
    ∀ i j : Fin 240, rootRelation i j = 0 ↔ i = j := by
  native_decide

/-- Exact finite check of all 240 rows and five relation classes. -/
theorem root_relation_regular_rows :
    RegularRows rootRelation rootClassPopulation := by
  change ∀ i : Fin 240, ∀ s : Fin 5,
    (Finset.univ.filter (fun j => rootRelation i j = s)).card =
      rootClassPopulation s
  native_decide

theorem root_dot_comm (i j : Fin 240) : rootDot i j = rootDot j i := by
  unfold rootDot
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem root_relation_symmetric (i j : Fin 240) :
    rootRelation i j = rootRelation j i := by
  simp [rootRelation, root_dot_comm]

theorem root_relation_regular_columns :
    RegularColumns rootRelation rootClassPopulation := by
  intro j s
  simpa only [root_relation_symmetric] using
    root_relation_regular_rows j s

/-- The source's actual 240-root relation lifts every class probability
vector to a normalized uniform-marginal joint distribution. -/
theorem root_class_preparation_is_uniform_joint_law
    (probability : Fin 5 → ℝ)
    (probability_nonnegative : ∀ s, 0 ≤ probability s)
    (probability_normalized : ∑ s, probability s = 1) :
    (∀ i j, 0 ≤ classPreparation rootRelation rootClassPopulation
      probability i j) ∧
    (∀ i, (∑ j, classPreparation rootRelation rootClassPopulation
      probability i j) = 1 / (240 : ℝ)) ∧
    (∀ j, (∑ i, classPreparation rootRelation rootClassPopulation
      probability i j) = 1 / (240 : ℝ)) ∧
    (∑ i, ∑ j, classPreparation rootRelation rootClassPopulation
      probability i j) = 1 := by
  simpa using class_preparation_is_uniform_joint_law rootRelation
    rootClassPopulation probability root_class_population_positive
    root_relation_regular_rows root_relation_regular_columns
    probability_nonnegative probability_normalized

end Continuance.SourcePairFiltering
