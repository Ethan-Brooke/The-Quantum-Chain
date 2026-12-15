/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_RoomsAndFamiliesTheRawTwoRingReadingAFamilysNumberAsASumOfThemTheTwoRoomsACoinSplitsAPlaceIntoAndTheConjugationT
title: Rooms and families: the raw two-ring reading, a family's number as a sum of them, the two rooms a coin splits a
 place into, and the conjugation T
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 18:37 Pacific: "lets close the gap", on the gap Seeker 194 names between the
 original receiver and the grid: every raw two-ring reading has four entries in {-1, 1}, and the first entry of
 either relay on such a reading is even, so no room has the relay's output as its raw reading. Record 155 reads one
 occupant's family by the sum of its members' numbers, ring by ring; this file names those sums.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. Raw q: each of the four entries is one or minus one: what two modulators read as a place's number
    (APFMark numOfTwo), one room.
 2. famPlus, famNeg, famSum: sums of numbers entry by entry, a negative, the sum of a list (nought for none).
 3. Family q: q is the sum of a list of raw readings: a family's number, record 155's sum of its members.
 4. SameParity q: the four entries are all even or all odd.
 5. scaleBy n q: n times q, entry by entry.
 6. splitA, splitB: the two rooms the relay splits a number into: the first ring read on both headings, and the
    second ring turned a quarter on the first heading and back a quarter on the second.
    splitBackA, splitBackB: the same for the mirror coin (the walk back's coin, relayBack).
    glassA, glassB: the same for the glass coin of Part 8.
 7. conjT: the Seeker's T of pass 194, (r, x, y, z) to (r, -x, -z, -y): each heading read the other way round.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMirrorAsASymmetryInversionAboutAPointThePartsExchangedATurnAtEachPlaceLinksAndStepsSeenInItTheTubeFormsTurnAndSideWeights

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3

/-- 1. One room: each entry is one or minus one. -/
def Raw (q : Num4) : Prop :=
  (q.r = 1 ∨ q.r = -1) ∧ (q.x = 1 ∨ q.x = -1) ∧ (q.y = 1 ∨ q.y = -1) ∧ (q.z = 1 ∨ q.z = -1)

/-- 2. Sums entry by entry. -/
def famPlus (a b : Num4) : Num4 := ⟨a.r + b.r, a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- 2. The negative. -/
def famNeg (a : Num4) : Num4 := ⟨-a.r, -a.x, -a.y, -a.z⟩

/-- 2. The sum of a list, nought for none. -/
def famSum : List Num4 → Num4
  | [] => ⟨0, 0, 0, 0⟩
  | m :: l => famPlus m (famSum l)

/-- 3. A family's number: the sum of a list of raw readings. -/
def Family (q : Num4) : Prop := ∃ l : List Num4, (∀ m ∈ l, Raw m) ∧ famSum l = q

/-- 4. All four entries even, or all four odd. -/
def SameParity (q : Num4) : Prop := (q.r - q.x) % 2 = 0 ∧ (q.x - q.y) % 2 = 0 ∧ (q.y - q.z) % 2 = 0

/-- 5. n times a number. -/
def scaleBy (n : ℤ) (q : Num4) : Num4 := ⟨n * q.r, n * q.x, n * q.y, n * q.z⟩

/-- 6. The relay's two rooms: the first ring on both headings; the second ring turned on, then turned back. -/
def splitA (q : Num4) : Num4 := ⟨q.r, q.x, q.r, q.x⟩
def splitB (q : Num4) : Num4 := ⟨-q.z, q.y, q.z, -q.y⟩

/-- 6. The mirror coin's two rooms. -/
def splitBackA (q : Num4) : Num4 := ⟨q.r, q.x, q.x, -q.r⟩
def splitBackB (q : Num4) : Num4 := ⟨q.y, q.z, -q.z, q.y⟩

/-- 6. The glass coin's two rooms. -/
def glassA (q : Num4) : Num4 := ⟨q.x, -q.r, -q.r, -q.x⟩
def glassB (q : Num4) : Num4 := ⟨q.z, -q.y, q.y, q.z⟩

/-- 7. The Seeker's T (pass 194): each heading read the other way round. -/
def conjT (q : Num4) : Num4 := ⟨q.r, -q.x, -q.z, -q.y⟩

end APFSib.Undoing
