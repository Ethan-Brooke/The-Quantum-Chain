/-
name: APFVoid_The_four_places_fit_in_sixteen_of_the_inner_marks_and_a_trial_at_an_edge_the_exchange_and_the_stop_test_are_original_words_at_the_original_keys
title: The four places fit in sixteen of the inner marks, and a trial at an edge, the exchange and the stop test are original words at the original keys
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 card, readback, first, next, moves, endTest, endFee: how the line is written, moved and closed.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLineOfFourPlacesWrittenInTheInnerMarks
import Theorems.Thm_APFVoid_Any_yes_or_no_of_the_eighteen_inner_marks_and_any_change_of_them_is_one_original_wire_and_one_listed_read_at_the_three_original_keys
import Theorems.Thm_APFVoid_Four_places_in_a_line_with_two_choices_of_the_next_meeting_at_the_fork_meet_all_four_pairs_in_just_four_steps_whichever_choice_is_made
import Definitions.Def_APFVoid_AWireForAnyQuestionOfTheInnerMarksAndAnyChangeOfThem
import Definitions.Def_APFVoid_FourPlacesInALineAndATrialAtOneEdgeOfIt

set_option autoImplicit false

noncomputable section

namespace Astra.LineWire096

open APFPaper1.Continuation APFOne LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open EmissionMultiplicity (W source kept)

open Line096 Crossings096 Crossings096.Tile

open JointFlight096 (Slot laps)

open JointReading096 (finalRoom)

open NativeGuard096 (Data data ask output law writes fee)

theorem card (x : Card) : unbox (box x 0) (box x 1) (box x 2) (box x 3) = x := by
  cases x with
  | L a | R a => cases a with
    | none => rfl
    | some y => fin_cases y <;> rfl

theorem readback (t : Line) : unpack (pack t) = t :=
  by
    have k (a b c d e f g h : Card) (w : a=e) (x : b=f) (y : c=g) (z : d=h) :
        Line.mk a b c d = Line.mk e f g h := by rw [w,x,y,z]
    exact k _ _ _ _ _ _ _ _ (card t.a) (card t.b) (card t.c) (card t.d)

theorem first (t : Line) (s : Room) :
    Executes step (init t) s (placed s t) ∧ tab (placed s t)=t ∧
    (placed s t).1=s.1 ∧ charge (init t) ⊆ keys := by
  refine ⟨(law _ _ _ _).mpr ⟨rfl,rfl⟩,?_,rfl,fee _ _⟩
  rw [tab,placed,(writes _ _ _).1]; exact readback t

theorem next (u : Try) (s z : Room) :
    Executes step (check u) s z ↔ permits (tab s) u=true ∧ z=put s u :=
  law _ _ _ _

theorem moves (s : Room) (u : Try) :
    tab (put s u)=swap (tab s) u.1 ∧ (put s u).1=s.1 := by
  refine ⟨?_,rfl⟩
  rw [tab,put,(writes _ _ _).1,changeAt,readback]; rfl

theorem endTest (s z : Room) :
    Executes step finish s z ↔ stop (tab s)=true ∧ z=(s.1,kept.2) := by
  have clean := HeldRoute096.cleanRun (output halt id s)
  constructor
  · intro h
    obtain ⟨_,a,b⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨hit,rfl⟩ := (law _ _ _ _).mp a
    exact ⟨hit,(Seeker.Pair083.reached83 _ b).symm.trans (Seeker.Pair083.reached83 _ clean)⟩
  · rintro ⟨h,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(law _ _ _ _).mpr ⟨h,rfl⟩,clean⟩

theorem endFee : charge finish ⊆ keys := by
  have h : charge HeldRoute096.clean ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire APFMark.Inside.twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  rw [finish,charge_append]
  exact Finset.union_subset (fee _ _) h

end Astra.LineWire096
