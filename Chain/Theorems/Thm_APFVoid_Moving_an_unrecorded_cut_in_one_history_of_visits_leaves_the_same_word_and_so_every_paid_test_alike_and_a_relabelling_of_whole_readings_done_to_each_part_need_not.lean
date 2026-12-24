/-
name: APFVoid_Moving_an_unrecorded_cut_in_one_history_of_visits_leaves_the_same_word_and_so_every_paid_test_alike_and_a_relabelling_of_whole_readings_done_to_each_part_need_not
title: Moving an unrecorded cut in one history of visits leaves the same word and so every paid test alike, and a relabelling of whole readings done to each part need not
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 points, paid, equal, write, literal, before, finishAt, separate, wordAction, control.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheClassOfAWordUnderEveryPaidContinuationOfItsWholeHistoryAndAHistoryCutInTwo
import Theorems.Thm_APFVoid_A_vacant_visit_reaches_six_on_the_reference_where_no_visit_reaches_two_and_leaving_out_the_vacant_visits_or_doubling_every_visit_each_breaks_one_of_the_two_conditions
import Theorems.Thm_APFVoid_A_relabelling_of_every_word_that_undoes_itself_keeps_every_cancelling_of_two_parts_at_all_lengths_and_still_brings_one_visit_to_two_rounds_so_these_do_not_settle_it
import Definitions.Def_APFVoid_TheReplyThatLeavesOutVacantVisitsAndTheReplyThatDoublesEveryVisit
import Definitions.Def_APFVoid_TheRelabellingOfEveryWordByItsLengthAndItsSignedExcess

set_option autoImplicit false

noncomputable section

namespace Astra.Divide047

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

theorem points (C : NNReal) (w v : W) :
    point C w=point C v ↔ profile C w=profile C v :=
  ⟨fun h => congrArg (Quot.lift (fun x => profile C x) fun _ _ e => e) h,
   fun h => Quot.sound h⟩

theorem paid (C : NNReal) (w v : W) :
    point C w=point C v ↔ Spent096.same C w v := by
  rw [points]
  constructor
  · intro e g u
    exact Iff.of_eq (congrFun e ⟨g,u⟩)
  · intro h
    funext q; rcases q with ⟨g,u⟩
    exact propext (h u)

theorem equal (p q : Tape) :
    atEnd p=atEnd q ↔ p.length=q.length ∧ val p=val q :=
  (paid _ _ _).trans (exactSame p q)

theorem write (p q : Tape) : play (p++q)=(play q).append (suffix p) := by
  induction p with
  | nil => simp [suffix,Word.append_nil]
  | cons i p ih =>
    rw [List.cons_append,play,suffix,ih]
    cases i <;> simp only [Lone096.add,Word.append_assoc]

theorem literal (p q : Tape) : divided p q=divided (p++q) [] := by
  rw [divided,divided,←write,←write,List.append_nil]

theorem before (p q : Tape) (C : NNReal) (u : W) :
    point C ((divided p q).append u)=point C ((divided (p++q) []).append u) := by
  rw [literal]

theorem finishAt (p q : Tape) : (divided p q).append finish=done (p++q) := by
  rw [divided,←write,done]

/-- A single answer function on the one delivered reading cannot also
    implement arbitrary independent changes of the parts. -/
theorem separate {F : Tape → Tape}
    (J : PhysicalState (profile 2) → PhysicalState (profile 2))
    (h : ∀ p q, J (atEnd (p++q))=atEnd (F p++F q)) : Cut046.slide F := by
  intro p q
  apply (paid _ _ _).mp
  change atEnd _=atEnd _
  rw [←h,←h,List.append_nil]

theorem wordAction (F : Tape → Tape)
    (h : ∀ p q, atEnd p=atEnd q → atEnd (F p)=atEnd (F q)) :
    ∃ J : PhysicalState (profile 2) → PhysicalState (profile 2),
      ∀ p, J (atEnd p)=atEnd (F p) := by
  classical
  let J := fun x : PhysicalState (profile 2) =>
    if e : ∃ p, atEnd p=x then atEnd (F (Classical.choose e)) else x
  refine ⟨J,fun p => ?_⟩
  have e : ∃ q, atEnd q=atEnd p := ⟨p,rfl⟩
  unfold J
  rw [dif_pos e]
  exact h _ _ (Classical.choose_spec e)

theorem control :
    (∃ J : PhysicalState (profile 2) → PhysicalState (profile 2),
      ∀ p, J (atEnd p)=atEnd (AllPairs046.change p)) ∧
    ¬(∃ J : PhysicalState (profile 2) → PhysicalState (profile 2),
      ∀ p q, J (atEnd (p++q))=atEnd (AllPairs046.change p++AllPairs046.change q)) := by
  constructor
  · apply wordAction
    intro p q h
    exact (paid _ _ _).mpr ((AllPairs046.preserves p q).mpr ((paid _ _ _).mp h))
  · rintro ⟨j,h⟩
    exact AllPairs046.misses.2 (separate j h)

end Astra.Divide047
