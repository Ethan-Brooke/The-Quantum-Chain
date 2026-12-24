/-
name: APFVoid_If_the_whole_run_is_made_again_on_the_turned_pair_in_place_of_one_meeting_then_any_number_of_rounds_made_alike_in_both_cancels
title: If the whole run is made again on the turned pair in place of one meeting then any number of rounds made alike in both cancels
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 runs, opposite, response, balance, contrast.
note: P10 is not claimed derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunFollowedByAWholeRunOnTheTurnedPair
import Theorems.Thm_APFVoid_With_one_place_filled_on_each_side_a_turn_of_both_cards_and_one_more_meeting_of_that_pair_give_nought_exactly_when_no_further_round_was_made
import Definitions.Def_APFVoid_TheLoadOfOnePlaceOnEachSideItsTurnedFormAndTheTestOfOneMoreMeeting

set_option autoImplicit false

noncomputable section

namespace Astra.Rerun096

open APFPaper1.Continuation APFOne

open EmissionMultiplicity (source W)

open FourChecks096 (Trace a)

open JointReading096 (finalRoom measured)

open LiveRounds096 (three four block)

open Line096 (Pass Try)

open Complete096 (input)

open SingleReturn096 (single turned turn)

open SameStop096 (Ends)

open Reopen096 (flipWord)

open OpenContact096 (read sign advance zero)

open Diagonal096 (slots)

open ReturnPass096 (blank)

open AtStop096 (watch base)

open HeldPortGate (applyWire)

open CommonLine096 (spin)

theorem runs {p q e f}
    (hp : Pass (input single single) p e) (hq : Pass (input turned turned) q f)
    (t u : Trace) : Ends (both p q t u) (hits t u) := by
  obtain ⟨_,k,_,_⟩ := AtStop096.accepted hp t
  obtain ⟨_,r⟩ := Reopen096.pass (Reopen096.reopen (turn k)) hq
  obtain ⟨_,s,_⟩ := AtStop096.held r u
  unfold hits
  rw [show slots (u++block) turned turned=slots u turned turned ++ slots block turned turned by
        rw [slots,List.map_append]; rfl,List.append_assoc]
  exact Reopen096.close s

theorem opposite (t : Trace) : read t turned turned = -(t.count a:ℤ) := by
  induction t with
  | nil => rw [zero]; simp
  | cons i t ih =>
    have v : sign i turned turned=(if i=a then -1 else 0) := by
      rcases i with ⟨j,k⟩; cases j <;> cases k <;> decide +kernel
    rw [advance,ih,v,List.count_cons]
    by_cases e : i=a <;> simp [e]

theorem response (t u : Trace) : measured 2 (hits t u)=(t.count a:ℤ)-u.count a := by
  have k := opposite (u++block)
  have j := UnitVoid096.atOne (t++block)
  rw [OpenContact096.bind,JointReading096.decoded 2 four.ge,List.count_append] at k j
  rw [hits,JointReading096.decoded 2 four.ge,List.map_append,List.sum_append,k]
  unfold single
  rw [j]; omega

theorem balance {p q e f}
    (hp : Pass (input single single) p e) (hq : Pass (input turned turned) q f)
    (t u : Trace) : blank (both p q t u) ↔ t.count a=u.count a := by
  have h := LevelTrial096.edges (runs hp hq t u)
  have k := h.2.2
  rw [response] at k
  rw [blank,h.1.csSup_eq,h.2.1.csSup_eq]
  omega

theorem contrast {p q e f}
    (hp : Pass (input single single) p e) (hq : Pass (input turned turned) q f)
    (t : Trace) (extra : 0<t.count a) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (both p q t t) (finalRoom (hits t t)) ∧
    blank (both p q t t) ∧ ¬blank (SingleReturn096.test p t) ∧
    Spent096.same 1 (both p q t t) (SingleReturn096.test p t) := by
  have w := runs hp hq t t
  refine ⟨ReturnPass096.registered w,(balance hp hq t t).mpr rfl,?_,
    (Spent096.terminal w (SingleReturn096.trial hp t) 1 three.ge).mpr
      (.inl (by rw [three]; norm_num))⟩
  rw [SingleReturn096.unitAt hp,UnitVoid096.atOne,UnitVoid096.atOne,List.count_append,
    show block.count a=1 by decide +kernel,show [a].count a=1 by decide +kernel]
  omega

end Astra.Rerun096
