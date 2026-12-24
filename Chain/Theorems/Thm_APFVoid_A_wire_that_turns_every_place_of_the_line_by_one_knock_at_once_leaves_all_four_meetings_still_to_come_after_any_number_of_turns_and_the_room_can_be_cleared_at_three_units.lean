/-
name: APFVoid_A_wire_that_turns_every_place_of_the_line_by_one_knock_at_once_leaves_all_four_meetings_still_to_come_after_any_number_of_turns_and_the_room_can_be_cleared_at_three_units
title: A wire that turns every place of the line by one knock at once leaves all four meetings still to come after any number of turns, and the room can be cleared at three units
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 gates, readings, orbit, repeatBits, liveCycle, chargeSpin, run, untouched, bypass: the turn of the whole line.
note: This wire is not the original double knock on the two banks. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWireThatTurnsEveryPlaceOfTheLineAtOnce
import Theorems.Thm_APFVoid_On_096_neither_of_the_two_banks_can_be_moved_by_both_of_the_later_single_knocks_whatever_word_was_run_before_and_any_run_of_double_knocks_can_be_cleared_with_no_meeting
import Definitions.Def_APFVoid_TheTwoOriginalKnocksOneAfterTheOtherAndWhatTheyDoToTwoHeldBanks

set_option autoImplicit false

noncomputable section

namespace Astra.CommonLine096

open APFPaper1.Continuation APFOne LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open EmissionMultiplicity (W source)

open JointReading096 (Family finalRoom)

open Line096 LineWire096 Crossings096 Crossings096.Tile

open HeldPortGate (acted applyWire)

open NativeGuard096 (data Data)

open TwoInputs096 (Phase)

open Seeker.Interface149 (eight)

/-- The two output gates of an original held ring under a quarter knock. -/
theorem gates (x : Phase) : eight (x+1) 3=(!eight x 7) ∧ eight (x+1) 7=eight x 3 := by
  fin_cases x <;> decide +kernel

theorem readings (s : Room) : data (rise s)=roll (data s) ∧ (rise s).2.1=s.2.1 ∧
    (rise s).1=s.1 := by
  refine ⟨?_,?_,rfl⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

theorem orbit (s : Room) : tab (rise s)=rotate (tab s) := by
  have q (f p a b : Bool) : unbox f p (!b) a=one (unbox f p a b) := by
    cases f <;> cases p <;> cases a <;> cases b <;> rfl
  have go (d : Data) : unpack (roll d)=rotate (unpack d) := by
    change Line.mk (unbox (d 0) (d 1) (!d 3) (d 2)) (unbox (d 4) (d 5) (!d 7) (d 6))
      (unbox (d 8) (d 9) (!d 11) (d 10)) (unbox (d 12) (d 13) (!d 15) (d 14)) = _
    rw [q,q,q,q]; rfl
  rw [tab,(readings s).1,go]; rfl

theorem repeatBits (s : Room) : data (rise^[4] s)=data s := by
  change data (rise (rise (rise (rise s))))=_
  simp only [readings]
  funext i; fin_cases i <;> simp [roll]

theorem liveCycle (s : Room) : tab (rise^[4] s) = tab s := by
  rw [tab,repeatBits]; rfl

theorem chargeSpin : charge (applyWire spin) ⊆ keys := by
  change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators spin)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _

theorem run (a b : Family) (n : ℕ) :
    Executes step (played a b n) source (atCut a b n) ∧ charge (played a b n)=keys ∧
    (atCut a b n).1=(finalRoom []).1 ∧ tab (atCut a b n)=advanced a b n := by
  induction n with
  | zero => exact Once096.once a b
  | succ n ih =>
    have e : atCut a b (n+1)=rise (atCut a b n) := Function.iterate_succ_apply' _ _ _
    rw [played,e,charge_append,ih.2.1,Finset.union_eq_left.mpr chargeSpin,orbit,ih.2.2.2]
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,_,⟨trivial,rfl⟩,rfl⟩,rfl,ih.2.2.1,?_⟩
    simp only [advanced,Function.iterate_succ_apply']
    rfl

theorem untouched (a b : Family) (n : ℕ) :
    let t := tab (atCut a b n)
    (due (four t)).length=4 ∧ enabled t .bc=true ∧ stop t=false := by
  rw [(run a b n).2.2.2]; exact ⟨rfl,rfl,rfl⟩

theorem bypass (a b : Family) (n : ℕ) (C : NNReal) :
    let w := (played a b n).append HeldRoute096.clean
    Executes step w source (finalRoom []) ∧ charge w=keys ∧
    (InClass C gTwo source ⟨gTwo,w⟩ ↔ 3≤cap C gTwo) :=
  Banks096.clear (run a b n).1 (run a b n).2.1 (run a b n).2.2.1 C

end Astra.CommonLine096
