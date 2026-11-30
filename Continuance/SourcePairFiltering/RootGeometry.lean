import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# PUB04 doubled-coordinate root data

Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
Each root's eight doubled coordinates are stored as one base-5 natural,
with digit `x_k + 2`. The source-binding verifier regenerates this file.
The checked population theorem concerns only row zero, not all 240 rows.
-/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootCodes : Array Nat := #[
  195300, 195320, 195304, 195324, 195260, 195360, 195264, 195364, 195060, 195560, 195064, 195564, 194060, 196560, 194064, 196564,
  189060, 201560, 189064, 201564, 164060, 226560, 164064, 226564, 39060, 351560, 39064, 351564, 195252, 195352, 195272, 195372,
  195052, 195552, 195072, 195572, 194052, 196552, 194072, 196572, 189052, 201552, 189072, 201572, 164052, 226552, 164072, 226572,
  39052, 351552, 39072, 351572, 195012, 195512, 195112, 195612, 194012, 196512, 194112, 196612, 189012, 201512, 189112, 201612,
  164012, 226512, 164112, 226612, 39012, 351512, 39112, 351612, 193812, 196312, 194312, 196812, 188812, 201312, 189312, 201812,
  163812, 226312, 164312, 226812, 38812, 351312, 39312, 351812, 187812, 200312, 190312, 202812, 162812, 225312, 165312, 227812,
  37812, 350312, 40312, 352812, 157812, 220312, 170312, 232812, 32812, 345312, 45312, 357812, 7812, 320312, 70312, 382812,
  97656, 285156, 260156, 135156, 255156, 130156, 105156, 292656, 254156, 129156, 104156, 291656, 99156, 286656, 261656, 136656,
  253956, 128956, 103956, 291456, 98956, 286456, 261456, 136456, 97956, 285456, 260456, 135456, 255456, 130456, 105456, 292956,
  253916, 128916, 103916, 291416, 98916, 286416, 261416, 136416, 97916, 285416, 260416, 135416, 255416, 130416, 105416, 292916,
  97716, 285216, 260216, 135216, 255216, 130216, 105216, 292716, 254216, 129216, 104216, 291716, 99216, 286716, 261716, 136716,
  253908, 128908, 103908, 291408, 98908, 286408, 261408, 136408, 97908, 285408, 260408, 135408, 255408, 130408, 105408, 292908,
  97708, 285208, 260208, 135208, 255208, 130208, 105208, 292708, 254208, 129208, 104208, 291708, 99208, 286708, 261708, 136708,
  97668, 285168, 260168, 135168, 255168, 130168, 105168, 292668, 254168, 129168, 104168, 291668, 99168, 286668, 261668, 136668,
  253968, 128968, 103968, 291468, 98968, 286468, 261468, 136468, 97968, 285468, 260468, 135468, 255468, 130468, 105468, 292968
]

def rootCoord (i : Fin 240) (k : Fin 8) : Int :=
  Int.ofNat (((rootCodes[i.val]!) / 5 ^ k.val) % 5) - 2

def rootDot (i j : Fin 240) : Int :=
  ∑ k : Fin 8, rootCoord i k * rootCoord j k

/-- Relation indices 0,1,2,3,4 encode root inner products
2,1,0,-1,-2 respectively. -/
def rootRelation (i j : Fin 240) : Fin 5 :=
  if rootDot i j = 8 then 0 else
  if rootDot i j = 4 then 1 else
  if rootDot i j = 0 then 2 else
  if rootDot i j = -4 then 3 else 4

def rootGeometryPopulation : Fin 5 → Nat :=
  ![1, 56, 126, 56, 1]

theorem root_codes_length : rootCodes.size = 240 := by decide

theorem root_all_squared_norm_eight :
    ∀ i : Fin 240, rootDot i i = 8 := by
  decide

theorem root_codes_distinct : rootCodes.toList.Nodup := by
  decide

/-- Exact first-row population certificate; uniformity over every
root remains a separate graph-geometry obligation. -/
theorem root_row_zero_populations :
    ∀ s : Fin 5,
      (Finset.univ.filter (fun j : Fin 240 =>
        rootRelation 0 j = s)).card = rootGeometryPopulation s := by
  decide

end Continuance.SourcePairFiltering
