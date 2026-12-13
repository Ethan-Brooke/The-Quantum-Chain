/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_OnePlusIAPlacesNumberScaledRingByRingTheGridFieldCalibratedAndTheRawUnitOfEachWayOfAHeldRing
title: One plus i; a place's number scaled ring by ring; the grid's field calibrated; and the raw unit of each way of
 a held ring
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 09:52: "Proceed", after G′ (MSG sib 451). Seeker 159's parity point (a bare
 quarter-turn response has parts of opposite parity; a tally's number, of one parity). This packet's sixteenth file
 (placeNum, ringsOf). Basis line: built against master c526a19, BASIS 58; bears on record 107 and call 8; no counted
 end imports it.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (onePlusI) The Gaussian number 1 + i.
 2. (scaleNum) A place's number with each heading's Gaussian number multiplied by c.
 3. (calib) A field of the grid world with every place's number multiplied by 1 + i, ring by ring.
 4. (unitOfWay) The raw unit of each way of a held ring: 1 for marks 3 and 7 both unturned, i for mark 3 turned,
    −1 for both turned, −i for mark 7 turned.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoHeldRingsNumbersAsTheNumberOfAPlaceOfTheGridWorldWhatAFamilyOfContextsPutsAtAPlaceTheGridsTurnReadOnTheRingsAndAKnockOfOneRing

set_option autoImplicit false

namespace APFSib.MobiusOccupant.Calibration

open APFPaper6.TurnRule3 APFSib.MobiusOccupant.RingsAsFields

/-- 1. The Gaussian number 1 + i. -/
def onePlusI : GaussianInt := ⟨1, 1⟩

/-- 2. A place's number with each heading's Gaussian number multiplied by `c`. -/
def scaleNum (c : GaussianInt) (q : Num4) : Num4 := placeNum fun k => c * ringsOf q k

/-- 3. A field of the grid world with every place's number multiplied by 1 + i, ring by ring. -/
def calib (ψ : V3 → Num4) : V3 → Num4 := fun p => scaleNum onePlusI (ψ p)

/-- 4. The raw unit of each way of a held ring. -/
def unitOfWay : Bool → Bool → GaussianInt
  | false, false => ⟨1, 0⟩
  | true, false => ⟨0, 1⟩
  | true, true => ⟨-1, 0⟩
  | false, true => ⟨0, -1⟩

end APFSib.MobiusOccupant.Calibration
