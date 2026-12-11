/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 298, 2026-11-29; not gated, not reviewed)
name: APFOne_TheQuarterWordsMeetingAndPartingPlacesFromEachContextAsOffsetsFromThePartnersPlace
title: The quarter word's meeting and parting places from each context, as offsets from the partner's place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 14:47 Pacific: "Okay, let's continue." Sib's MSG_244 (14:35): "The
 split: agreed. You take the 32 as all the branches, and I take the measurement part." Sib's call-67 file (row 144:
 four_reach, the twelve places at the origin from context 0). Pass 297's Def (qwBranch).
status: SUPPLIED definitions: places named. Nothing is derived from the inputs.
statement: in words.
 1. along k o: the part of the offset o along the axis k.
 2. qwMeetOff c o: from context c, the four offsets where the carrier's fields meet, one step either way along c and
    along c + 2, and none along c + 1.
 3. qwPartOff c o: the eight where they part, one step either way along c and along c + 2, and two either way along
    c + 1.
note: The carrier's four ticks from context c run along c + 1, c + 2, c and c + 1 (axesFrom c 4). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false

open APFPaper6.TurnRule3

namespace APFOne.QuarterAll

/-- 1. The part of an offset along an axis. -/
def along (k : Fin 3) (o : V3) : ℤ := if k = 0 then o.x else if k = 1 then o.y else o.z

/-- 2. The four offsets where the carrier's fields meet, from context `c`. -/
def qwMeetOff (c : Fin 3) (o : V3) : Prop :=
  (along c o = 1 ∨ along c o = -1) ∧ along (c + 1) o = 0 ∧ (along (c + 2) o = 1 ∨ along (c + 2) o = -1)

/-- 3. The eight offsets where they part, from context `c`. -/
def qwPartOff (c : Fin 3) (o : V3) : Prop :=
  (along c o = 1 ∨ along c o = -1) ∧ (along (c + 1) o = 2 ∨ along (c + 1) o = -2) ∧
    (along (c + 2) o = 1 ∨ along (c + 2) o = -1)

end APFOne.QuarterAll
