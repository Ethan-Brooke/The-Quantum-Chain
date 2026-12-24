/-
name: APFVoid_With_a_decoder_for_each_later_question_that_does_not_see_how_the_total_was_made_up_the_one_visit_is_carried_to_a_history_exactly_when_the_fourth_nought_holds
title: With a decoder for each later question that does not see how the total was made up, the one visit is carried to a history exactly when the fourth nought holds
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 descent, ordinary, intact, criterion, reversal.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AChangeThatLeavesADecoderForEachLaterQuestionAndOneThatKeepsOneVisitApartFromNone
import Theorems.Thm_APFVoid_If_a_change_of_words_of_one_length_can_still_be_read_after_two_parts_have_merged_then_it_is_affine_and_if_it_keeps_one_apart_from_nought_it_is_nothing_or_the_turn_over
import Theorems.Thm_APFVoid_A_history_of_visits_that_passes_the_three_reversal_noughts_gives_the_fourth_exactly_when_its_filled_pair_alone_reads_as_one_visit_made_up_with_vacant_ones
import Definitions.Def_APFVoid_WhatAChangeDoesToNoughtAndToOneMoreVisit
import Definitions.Def_APFVoid_AChangeThatBringsOneVisitMadeUpWithVacantOnesToTheReadingOfAFilledPairInAHistory

set_option autoImplicit false

noncomputable section

namespace Astra.After046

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

open Compare046 (afterMerge sizes)

open RoundVoid096 (reversals check)

open Isolated046 (supplies)

theorem descent {m F} (h : asks m F) : afterMerge m F := by
  intro p q r s a b c d eq g u
  obtain ⟨j,v,k⟩ := h u
  exact (k p q a b).trans ((eq v).trans (k r s c d).symm)

theorem ordinary (m : ℕ) : asks m id := by
  intro g u
  exact ⟨g,u,fun _ _ _ _ => Iff.rfl⟩

theorem intact {t : Trace} (h : reversals t) (ne : 0<t.length)
    {F : Tape → Tape} (u : supplies t F) (w : sizes t.length F)
    (d : apart t.length F) (g : afterMerge t.length F) :
    allOnce t ∧ ∀ p : Tape, p.length=t.length → same (F p) p := by
  have v := ((Isolated046.sameRoom _ _).mp u).2
  obtain ⟨n,len,e⟩ := (Rounds096.balanced 2 four.ge t).mp h
  rw [e a] at v
  rcases Total046.rigid ne w g d with pos|neg
  · have z := ((exactSame _ _).mp (pos _ (Balance046.length ne))).2
    rw [value] at z
    refine ⟨fun i => ?_,pos⟩
    have y : (n:ℤ)=1 := v.symm.trans z
    rw [e i];omega
  · have z := ((exactSame _ _).mp (neg _ (Balance046.length ne))).2
    rw [(opposite _).2,value] at z
    have y : (n:ℤ)= -1 := v.symm.trans z
    omega

theorem criterion {t : Trace} (h : reversals t) (ne : 0<t.length) :
    check t ↔ ∃ F : Tape → Tape, supplies t F ∧ sizes t.length F ∧
      apart t.length F ∧ asks t.length F := by
  constructor
  · intro z
    refine ⟨id,(Isolated046.original h ne).mp z,fun _ e => e,?_,ordinary _⟩
    intro eq
    have e := ((exactSame _ _).mp eq).2
    rw [id_eq,id_eq,value,value] at e
    omega
  · rintro ⟨F,u,w,d,g⟩
    exact ((RoundVoid096.exactly t).mpr (intact h ne u w d (descent g)).1).2

/-- Taking the actual opposite in every position is compatible with
    forgetting the split. It preserves size even on a repeated block. -/
theorem reversal (m : ℕ) : sizes m rev ∧ afterMerge m rev ∧
    (∀ p : Tape, rev (rev p)=p) ∧ ∀ t : Tape, blank (done (t++rev t)) := by
  refine ⟨fun p hp => (opposite p).1.trans hp,?_,Balance046.reverseTwice,?_⟩
  · intro p q r s a b c d eq
    have z := ((exactSame _ _).mp eq).2
    rw [together,together] at z
    rw [exactSame,List.length_append,List.length_append,(opposite p).1,
      (opposite q).1,(opposite r).1,(opposite s).1,a,b,c,d,together,together,
      (opposite p).2,(opposite q).2,(opposite r).2,(opposite s).2]
    exact ⟨rfl,by omega⟩
  · intro t
    rw [Balance046.zero,together,(opposite _).2]; omega

end Astra.After046
