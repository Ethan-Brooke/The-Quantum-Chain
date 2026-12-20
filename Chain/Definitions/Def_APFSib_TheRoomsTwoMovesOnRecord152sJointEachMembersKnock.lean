/-
APF Foundation Ledger — definitions DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_TheRoomsTwoMovesOnRecord152sJointEachMembersKnock
title: The room's two moves on record 152's joint, each member's knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 16:40: "Yes proceed on the msg and p10". Sib 612 item 3: P10 (the 00:55 ruling,
 the shared turn); Sib 555 and 556's R2, every test forgets which member turned, as a statement about futures.
status: one definition, on Sib 546's joint (APFSib.JointSheets): the machine whose moves are the two members' knocks.
statement: roomMove false = the first member's knock; roomMove true = the second member's knock.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointOfTwoOccupantsAsRecord152CountsItPairByPairEachMembersKnockTheProductReadingAndTheScore
import Definitions.Def_APFSib_AMachineItsCausalStatesAndTheRingOfQuarterTurnsWithItsStrings

set_option autoImplicit false

namespace APFSib.JointFutures

open APFSib.JointSheets

/-- The room's two moves: each member's knock. -/
def roomMove : Bool → JointM → JointM
  | false, C => knockFirst C
  | true, C => knockSecond C

end APFSib.JointFutures
