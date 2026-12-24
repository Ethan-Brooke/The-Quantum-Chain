/-
name: APFVoid_On_096_neither_of_the_two_banks_can_be_moved_by_both_of_the_later_single_knocks_whatever_word_was_run_before_and_any_run_of_double_knocks_can_be_cleared_with_no_meeting
title: On 096 neither of the two banks can be moved by both of the later single knocks, whatever word was run before, and any run of double knocks can be cleared with no meeting
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. noBank, noPrior: at every room and after every word.
 2. oneFee, stepBoth, turns, cleanFee, price, clear, skip: the two knocks done together, their price, and the clearing.
note: A value read across both banks is another matter, and is in the row on Between096. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoOriginalKnocksOneAfterTheOtherAndWhatTheyDoToTwoHeldBanks
import Theorems.Thm_APFVoid_A_rule_that_looks_only_at_the_marks_as_they_stand_picks_one_whole_run_two_such_rules_differ_at_the_fork_and_end_alike_and_the_calculus_also_lets_one_skip_the_meetings
import Theorems.Thm_APFVoid_In_that_run_a_member_and_its_reverse_leave_the_empty_room_for_any_partner_on_either_side_and_two_alike_on_both_sides_give_four_times_the_answer
import Theorems.Thm_APFVoid_After_the_contact_a_knock_of_the_first_bank_leaves_the_stored_ring_where_it_stands_and_a_knock_of_the_second_moves_it_one_step_on
import Definitions.Def_APFVoid_AChoiceOfTheNextMeetingFromTheMarksAsTheyStand

set_option autoImplicit false

noncomputable section

namespace Astra.Banks096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Knock132 (after nativeWord)

open Seeker.Prepare150 (atPhase advance)

open TwoInputs096 (Phase Pair ready prep)

open JointReading096 (finalRoom)

open EmissionMultiplicity (source kept W)

/-- No choice of a word reaching the room can defeat locality of the two
    literal subsequent bank knocks. This says nothing about a derived test. -/
theorem noBank (s : Room) (j : Fin 2) :
    ¬∀ i : Fin 2, context89 (after i s).2 j ≠ context89 s.2 j := by
  intro h
  fin_cases j
  · exact h 1 (Seeker.Frame194.keepOther _ _ _ (by decide))
  · exact h 0 (Seeker.Frame194.keepOther _ _ _ (by decide))

theorem noPrior (s : Room) :
    ¬ ∃ (w : W) (z : Room) (j : Fin 2), Executes step w s z ∧
       ∀ i : Fin 2, context89 (after i z).2 j ≠ context89 z.2 j := by
  rintro ⟨_,z,j,_,k⟩
  exact noBank z j k

theorem oneFee (i : Fin 2) : charge (nativeWord i) ⊆ keys := by
  have a := Seeker.Prepare150.cost i 1
  change charge ((Seeker.Prepare150.knocks i 0).append (nativeWord i)) ⊆ keys at a
  rw [charge_append] at a
  exact (Finset.union_subset_iff.mp a).2

theorem stepBoth (s : Room) (p : Pair) (h : held s p) :
    Executes step both s (next s) ∧ charge both ⊆ keys ∧ (next s).1=s.1 ∧
    held (next s) (onBoth p) := by
  refine ⟨(executes_append step _ _ _ _).mpr
    ⟨_,Seeker.Knock132.nativeRuns _ _,Seeker.Knock132.nativeRuns _ _⟩,?_,?_,?_,?_⟩
  · rw [both,charge_append]; exact Finset.union_subset (oneFee _) (oneFee _)
  · exact (Seeker.Knock132.gridFixed _ _).trans (Seeker.Knock132.gridFixed _ _)
  · exact (Seeker.Frame194.keepOther _ 0 1 (by decide)).trans (advance _ _ _ h.1)
  · have r : atPhase 1 (after 0 s) p.2 :=
      (Seeker.Frame194.keepOther s 1 0 (by decide)).trans h.2
    exact advance _ _ _ r

theorem turns (p : Pair) (n : ℕ) :
    Executes step (trial p n) source (bank p n) ∧ charge (trial p n)=keys ∧
    (bank p n).1=(finalRoom []).1 ∧ held (bank p n) (onBoth^[n] p) := by
  induction n with
  | zero =>
    have h := TwoInputs096.twoHeld (finalRoom []) p
    have r := JointFlight096.whole []
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,r.1,h.1⟩,?_,h.2.2.1,h.2.2.2⟩
    rw [trial,charge_append,r.2,Finset.union_eq_left.mpr h.2.1]
  | succ n ih =>
    have z := stepBoth _ _ ih.2.2.2
    have u : bank p (n+1)=next (bank p n) := Function.iterate_succ_apply' _ _ _
    rw [u,Function.iterate_succ_apply',trial,charge_append,ih.2.1,Finset.union_eq_left.mpr z.2.1]
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,z.1⟩,rfl,z.2.2.1.trans ih.2.2.1,z.2.2.2⟩

theorem cleanFee : charge HeldRoute096.clean ⊆ keys := by
  change keptFrag _ _ _ (.marks (0,0) (.wire APFMark.Inside.twoModulators _)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _

theorem price {w : W} (h : charge w=keys) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,w⟩ ↔ (∃ z, Executes step w source z) ∧ 3≤cap C gTwo := by
  have size : (charge w).card=3 := by
    rw [h,← (TwoRouteCounts096.supplied []).2]; exact TwoRouteCounts096.prefixCost _
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [size]; exact ⟨fun h => h,fun h => h⟩

theorem clear {w : W} {z : Room} (run : Executes step w source z) (bill : charge w=keys)
    (a : z.1=(finalRoom []).1) (C : NNReal) :
    Executes step (w.append HeldRoute096.clean) source (finalRoom []) ∧
    charge (w.append HeldRoute096.clean)=keys ∧
    (InClass C gTwo source ⟨gTwo,w.append HeldRoute096.clean⟩ ↔ 3≤cap C gTwo) := by
  have h := HeldRoute096.cleanRun z
  have eq : (z.1,kept.2)=finalRoom [] := Prod.ext a (ContactRun096.booked _).symm
  rw [eq] at h
  have b : charge (w.append HeldRoute096.clean)=keys := by
    rw [charge_append,bill,Finset.union_eq_left.mpr cleanFee]
  have r := (executes_append step _ _ _ _).mpr ⟨_,run,h⟩
  exact ⟨r,b,(price b C).trans (and_iff_right ⟨_,r⟩)⟩

theorem skip (p : Pair) (n : ℕ) (C : NNReal) :
    Executes step ((trial p n).append HeldRoute096.clean) source (finalRoom []) ∧
    charge ((trial p n).append HeldRoute096.clean)=keys ∧
    (InClass C gTwo source ⟨gTwo,(trial p n).append HeldRoute096.clean⟩ ↔ 3≤cap C gTwo) :=
  clear (turns p n).1 (turns p n).2.1 (turns p n).2.2.1 C

end Astra.Banks096
