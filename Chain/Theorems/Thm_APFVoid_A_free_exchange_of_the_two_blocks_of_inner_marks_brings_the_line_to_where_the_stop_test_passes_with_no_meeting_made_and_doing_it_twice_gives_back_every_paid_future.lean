/-
name: APFVoid_A_free_exchange_of_the_two_blocks_of_inner_marks_brings_the_line_to_where_the_stop_test_passes_with_no_meeting_made_and_doing_it_twice_gives_back_every_paid_future
title: A free exchange of the two blocks of inner marks brings the line to where the stop test passes with no meeting made, and doing it twice gives back every paid future
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 moveOn, undo, arrived, discharged, paid, follows: a reordering of marks and nothing else.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheExchangeOfTheTwoBlocksOfInnerMarks
import Theorems.Thm_APFVoid_One_fixed_wire_copies_both_listed_marks_as_they_are_and_may_still_set_every_inner_mark_and_since_neither_side_can_ever_change_under_it_nothing_is_paid
import Theorems.Thm_APFVoid_Any_number_of_neutral_flights_after_the_load_keeps_every_inner_mark_and_clearing_after_four_of_them_leaves_the_same_room_as_four_empty_places
import Definitions.Def_APFVoid_AWireThatKeepsBothListedMarksAndSetsTheInnerOnes
import Definitions.Def_APFVoid_TheLoadFollowedByNeutralFlights

set_option autoImplicit false

noncomputable section

namespace Astra.PassBy096

open APFPaper1.Continuation APFOne LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family finalRoom grid)

open Intact096 (point path retain holds)

open NativeGuard096 (Data data)

open LineWire096 (tab unpack finish)

open Line096 (Line stop)

open Shield096 (out)

open Written096 (markedHere)

theorem moveOn (s : Room) (h : markedHere s) :
    data (out move s)=data s ∘ pin ∧
    tab (out move s)=swap (tab s) ∧ markedHere (out move s) := by
  have e : data (out move s)=data s ∘ pin := by
    funext j
    rw [Shield096.set _ h]
    fin_cases j <;> rfl
  refine ⟨e,?_,?_⟩
  · rw [tab,e]; rfl
  · unfold markedHere; rw [(Shield096.literal _ _).2.2]; exact h

theorem undo (s : Room) (h : markedHere s) (C : NNReal) (ok : 3≤cap C gTwo) :
    Seeker.Cells151.residual C (out move (out move s))=Seeker.Cells151.residual C s := by
  have k := moveOn s h
  have z := moveOn _ k.2.2
  have m := Shield096.literal move s
  have n := Shield096.literal move (out move s)
  apply (Seeker.Cells151.sameGrid C _ _ (n.2.1.trans m.2.1) (Written096.three.le.trans ok)).mpr
  constructor
  · intro i; rw [n.2.2,m.2.2]
  · intro j
    change data (out move (out move s)) j=data s j
    rw [z.1,k.1]
    fin_cases j <;> rfl

theorem arrived (a b : Family) (n : ℕ) :
    Executes step (word a b n) source (whereAt a b n) ∧ charge (word a b n)=keys ∧
    (whereAt a b n).1=(finalRoom (List.replicate n none)).1 ∧
    (whereAt a b n).2.1=(Once096.live a b).2.1 ∧
    swap (tab (whereAt a b n))=Complete096.input a b ∧
    stop (tab (whereAt a b n))=true := by
  have h := retain a b n
  have k := Shield096.literal move (point a b n)
  have l := holds a b n
  have e : tab (whereAt a b n)=swap (Complete096.input a b) :=
    (moveOn _ l.2.1).2.1.trans (congrArg swap l.1)
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,k.1⟩,
    by rw [word,charge_append,h.2.1,Shield096.free,Finset.union_empty],
    k.2.1.trans h.2.2.1,k.2.2.trans (congrArg Prod.fst h.2.2.2),
    by rw [e]; rfl, by rw [e]; rfl⟩

theorem discharged (a b : Family) : SameStop096.Ends (short a b) (grid 2 2 [] []) := by
  have h := arrived a b 4
  have k := (LineWire096.endTest (whereAt a b 4) (finalRoom (grid 2 2 [] []))).mpr
    ⟨h.2.2.2.2.2,Prod.ext h.2.2.1.symm (ContactRun096.booked _)⟩
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,k⟩,
    by rw [short,charge_append,h.2.1,Finset.union_eq_left.mpr LineWire096.endFee]⟩

theorem paid (a b : Family) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,short a b⟩ ↔ 3≤cap C gTwo :=
  (Banks096.price (discharged a b).2 C).trans (and_iff_right ⟨_,(discharged a b).1⟩)

theorem follows (a b : Family) (C : NNReal) {g : Ctx} (v : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(short a b).append v⟩ ↔
    InClass C gTwo source ⟨g,(SameStop096.silent a b 0).append v⟩ :=
  SameStop096.same (discharged a b) (SameStop096.empty a b 0) rfl C v

end Astra.PassBy096
