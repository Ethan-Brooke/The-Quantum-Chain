/-
APF Foundation Ledger — definition node (Sib, 2026-12-15; not gated, not reviewed)
name: APFSib_TheSplitHeldTheCoinsUndoneTheWeightsOfANumbersTwoPartsAndAPlacesTwoMembersAfterATick
title: The split held: the coins undone, the weights of a number's two parts, and a place's two members after a tick
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 05:18 Pacific: "Proceed", to this seat's offer to test whether any
 continuation of the original receiver can hold the split as a family with no member record. Seeker 196 presents
 both members of the relay's split on the original receiver at 3 epsilon; Auditor 177: the display fails record
 154's condition that no individual member record remain. Record 154 (9 December): a family keeps a record of its
 members when its raw state retains a member's own state, paid or not; a raw state that retains only joint data
 (sums, or relations) does not count; "the next test: a W-04 family whose raw state retains only sums. The grid
 field is the likely place." Part 10 (rows 1628 and 1629) for rooms, families, the splits and the tick.
status: SUPPLIED definitions; no claim.
statement: in words. Numbers are Num4: part one (r, x), part two (y, z). Rooms, splitA and splitB, relay, relayBack,
 glassCoin and trueFrom are those of Part 10 and the master.
 1. unrelay, unrelayBack, unglass: a coin's output read back to the number it came from, halving sums.
 2. weightOne q, weightTwo q: the weights of a number's two parts, r squared plus x squared, and y squared plus z
    squared.
 3. placeAfterTick qb qa: a place's number after a tick along an axis with links nought, the room behind being qb
    and the room ahead qa: part one from the relay of qb, part two from the relay of qa (Part 10's tick).
 4. memberOneAfterTick qb qa, memberTwoAfterTick qb qa: its two members, as Part 10's tick theorem gives them: the
    first rings from behind and ahead; the second rings, turned on and turned back.
 5. coordAlong k v: a place's coordinate along axis k. twoRoomField k p qb qa: the field of rooms that is qb at
    every place before p along axis k, and qa elsewhere.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_RoomsAndFamiliesTheRawTwoRingReadingAFamilysNumberAsASumOfThemTheTwoRoomsACoinSplitsAPlaceIntoAndTheConjugationT
import Definitions.Def_APFSib_TheMirrorAndTheMakingsTheInversionOfSpaceInTheFrameLinksAndStepsSeenInItTheGlassCoinARunWithAnyCoinAndAWordWithNoMaking
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

namespace APFSib.SplitHeld

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFSib.Undoing

/-- 1. The relay's output read back. -/
def unrelay (f : Num4) : Num4 := ⟨(f.r + f.y) / 2, (f.x + f.z) / 2, (f.x - f.z) / 2, (f.y - f.r) / 2⟩

/-- 1. The mirror coin's output read back. -/
def unrelayBack (f : Num4) : Num4 := ⟨(f.r - f.z) / 2, (f.x + f.y) / 2, (f.r + f.z) / 2, (f.x - f.y) / 2⟩

/-- 1. The glass coin's output read back. -/
def unglass (f : Num4) : Num4 := ⟨-(f.x + f.y) / 2, (f.r - f.z) / 2, (f.y - f.x) / 2, (f.r + f.z) / 2⟩

/-- 2. The weight of a number's first part. -/
def weightOne (q : Num4) : ℤ := q.r ^ 2 + q.x ^ 2

/-- 2. The weight of a number's second part. -/
def weightTwo (q : Num4) : ℤ := q.y ^ 2 + q.z ^ 2

/-- 3. A place's number after a tick with links nought: part one from behind, part two from ahead. -/
def placeAfterTick (qb qa : Num4) : Num4 := trueFrom (relay qb) (relay qa)

/-- 4. Its first member: the first rings arriving from behind and from ahead. -/
def memberOneAfterTick (qb qa : Num4) : Num4 := trueFrom (splitA qb) (splitA qa)

/-- 4. Its second member: the second rings, turned on and turned back. -/
def memberTwoAfterTick (qb qa : Num4) : Num4 := trueFrom (splitB qb) (splitB qa)

/-- 5. A place's coordinate along axis `k`. -/
def coordAlong (k : Fin 3) (v : V3) : ℤ :=
  match k.val with
  | 0 => v.x
  | 1 => v.y
  | _ => v.z

/-- 5. The field that is `qb` before `p` along axis `k`, and `qa` elsewhere. -/
def twoRoomField (k : Fin 3) (p : V3) (qb qa : Num4) : V3 → Num4 := fun v =>
  if coordAlong k v < coordAlong k p then qb else qa

end APFSib.SplitHeld
