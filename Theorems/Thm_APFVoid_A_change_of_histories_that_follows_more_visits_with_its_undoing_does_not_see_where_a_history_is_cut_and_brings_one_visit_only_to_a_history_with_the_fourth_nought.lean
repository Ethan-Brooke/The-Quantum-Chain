/-
name: APFVoid_A_change_of_histories_that_follows_more_visits_with_its_undoing_does_not_see_where_a_history_is_cut_and_brings_one_visit_only_to_a_history_with_the_fourth_nought
title: A change of histories that follows more visits, with its undoing, does not see where a history is cut, and brings one visit only to a history with the fourth nought
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 ready, cut, isolated, reflected, touch.
note: That the change follows more visits is a premise. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_A_change_of_histories_that_follows_more_visits_with_its_undoing_changes_no_reading_or_turns_every_reading_over
import Theorems.Thm_APFVoid_The_histories_of_visits_are_told_apart_alike_before_the_closing_and_after_it_and_a_live_history_can_be_run_on_by_any_further_visits_on_the_same_keys
import Definitions.Def_APFVoid_TheClassOfAHistoryOfVisitsBeforeItsClosing

set_option autoImplicit false

noncomputable section

namespace Astra.History047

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

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open Reach047 (can cone back along inverse reflect width)

open Isolated046 (supplies)

open RoundVoid096 (reversals check)

open Reach047 (respects follows)

theorem ready (F : Tape → Tape) :
    along F ↔
      (∀ p q, Live047.live p=Live047.live q → Live047.live (F p)=Live047.live (F q)) ∧
      (∀ p (i : Tap), ∃ s : Tape, point 2 ((play (F p)).append (suffix s)) =
        Live047.live (F (i::p))) := by
  have step (p : Tape) (i : Tap) : can (F p) (F (i::p)) ↔
      ∃ s : Tape, point 2 ((play (F p)).append (suffix s)) = Live047.live (F (i::p)) := by
    unfold can
    apply exists_congr
    intro s
    rw [←Divide047.write]
    exact (Live047.complete _ _).symm
  simp only [←step,Live047.complete]
  exact ⟨Reach047.laws,fun g => Reach047.derives g.1 g.2⟩

theorem cut {F G : Tape → Tape} (h : along F) (k : along G) (u : inverse F G)
    (v : inverse G F) : Cut046.slide F := by
  intro p q
  apply (Divide047.paid _ _ _).mp
  change atEnd _=atEnd _
  rw [equal,List.length_append,List.length_append,width h k u v,width h k u v,
    width h k u v,width h k u v,List.length_append,together,together]
  rcases Rays047.shape h k u v with a|a
  · have x (s : Tape) := ((equal _ _).mp (a s)).2
    rw [x,x,x,x,together,Balance046.nilVal];simp
  · have x (s : Tape) : val (F s)= -val s :=
      ((equal _ _).mp (a s)).2.trans (opposite s).2
    rw [x,x,x,x,together,Balance046.nilVal];simp [add_comm]

theorem isolated {t : Trace} (r : reversals t) (ne : 0<t.length)
    {F G : Tape → Tape} (h : along F) (k : along G) (u : inverse F G) (v : inverse G F)
    (a : supplies t F) : allOnce t ∧ check t ∧ ∀ p, atEnd (F p)=atEnd p := by
  have left : Cut046.undoes F G := fun p => (Divide047.paid _ _ _).mp (v p)
  have right : Cut046.undoes G F := fun p => (Divide047.paid _ _ _).mp (u p)
  have z := Cut046.primitive (cut h k u v) (cut k h v u) left right r ne a
  refine ⟨z.1,((RoundVoid096.exactly t).mpr z.1).2,?_⟩
  rcases Rays047.shape h k u v with yes|no
  · exact yes
  · have j := ((equal _ _).mp (no [up])).2
    rw [(opposite _).2,z.2.1,show val [up]=1 by rw [Balance046.head,Balance046.nilVal];rfl] at j
    omega

theorem reflected : along rev ∧ inverse rev rev := by
  constructor
  · intro p q a
    rw [cone] at a ⊢
    rw [(opposite p).1,(opposite p).2,(opposite q).1,(opposite q).2];omega
  · intro p
    rw [Balance046.reverseTwice]

theorem touch (p : Tape) : can p (up::p) := ⟨[up],rfl⟩

end Astra.History047
