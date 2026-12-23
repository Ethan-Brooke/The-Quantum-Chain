/-
name: APFVoid_Each_member_can_be_brought_up_once_by_its_own_knocks_while_the_other_bank_keeps_the_places_before_it_and_after_the_fourth_the_whole_line_stands_in_the_room
title: Each member can be brought up once by its own knocks while the other bank keeps the places before it, and after the fourth the whole line stands in the room
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 base, grid, aside, held, recorded, insert, shift, close, loaded: one place at a time, at the original keys.
note: The settings are given at the load. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_BringingUpOnePlaceAndSavingThoseBeforeIt
import Theorems.Thm_APFVoid_The_four_places_fit_in_sixteen_of_the_inner_marks_and_a_trial_at_an_edge_the_exchange_and_the_stop_test_are_original_words_at_the_original_keys
import Definitions.Def_APFVoid_TheLineOfFourPlacesWrittenInTheInnerMarks

set_option autoImplicit false

noncomputable section

namespace Astra.Feed096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators)

open Seeker.Dispatch (Room keys)

open Seeker.Prepare150 (knocks reached atPhase)

open Seeker.Interface149 (eight)

open Seeker.Domain089 (context89)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W)

open HeldPortGate (acted applyWire)

open Line096 LineWire096

open NativeGuard096 (Data data ask output law writes fee)

open Crossings096 (payload)

private theorem base (s : Room) : atPhase 1 (acted reset s) 0 := by
  unfold atPhase
  apply Prod.ext
  · rfl
  · funext j; fin_cases j <;> rfl

private theorem grid (i : Fin 2) (n : ℕ) (s : Room) : (reached i n s).1=s.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Seeker.Knock132.gridFixed _ _).trans ih

private theorem aside (i j : Fin 2) (ne : i≠j) (n : ℕ) (s : Room) :
    Seeker.Domain089.context89 (reached j n s).2 i = Seeker.Domain089.context89 s.2 i := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Seeker.Frame194.keepOther _ _ _ ne).trans ih

theorem held (s : Room) (x : Seat) :
    Executes step (play x) s (played s x) ∧ charge (play x) ⊆ keys ∧
    (played s x).1=s.1 ∧ queue (played s x)=queue s ∧
    atPhase 1 (played s x) (phase x) := by
  have k : charge (applyWire reset) ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators reset)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  have rot (p : Fin 4) : Seeker.Prepare150.nextPhase 0 p.val=p := by fin_cases p <;> rfl
  refine ⟨(executes_append step _ _ _ _).mpr
    ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,Seeker.Prepare150.runs _ _ _⟩,?_,grid _ _ _,?_,?_⟩
  · rw [play,charge_append]; exact Finset.union_subset k (Seeker.Prepare150.cost _ _)
  · exact congrArg fromFirst (aside 0 1 (by decide) (phase x).val (acted reset s))
  · have g := Seeker.Prepare150.go 1 _ 0 (base s) (phase x).val
    rw [rot] at g
    exact g

theorem recorded (s : Room) (x : Seat) : fresh x.isSome (data (played s x))=x := by
  have h := (held s x).2.2.2.2
  have a : data (played s x) 13=eight (phase x) 3 :=
    (Seeker.Timed150.rawGate 1 3 _).trans (congrFun (congrArg Prod.snd h) 3)
  have b : data (played s x) 17=eight (phase x) 7 :=
    (Seeker.Timed150.rawGate 1 7 _).trans (congrFun (congrArg Prod.snd h) 7)
  rw [fresh,a,b]
  cases x with
  | none => rfl
  | some y => fin_cases y <;> rfl

theorem insert (s : Room) (x : Seat) (last : Bool) :
    Executes step (putOne x last) s (done s x last) ∧ charge (putOne x last) ⊆ keys ∧
    (done s x last).1=s.1 := by
  have h := held s x
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,(law _ _ _ _).mpr ⟨rfl,rfl⟩⟩,?_,h.2.2.1⟩
  rw [putOne,charge_append]; exact Finset.union_subset h.2.1 (fee _ _)

theorem shift (s : Room) (x : Seat) :
    queue (done s x false) = ((queue s).2.1,(queue s).2.2,x) := by
  have t (d : Data) : saved (push x.isSome d)=((saved d).2.1,(saved d).2.2,fresh x.isSome d) := rfl
  rw [queue,done,(writes _ _ _).1,if_neg (by decide : ¬ false=true),t,recorded]
  change ((queue (played s x)).2.1,(queue (played s x)).2.2,x)=_
  rw [(held s x).2.2.2.1]

theorem close (s : Room) (x : Seat) :
    tab (done s x true) = load (queue s).1 (queue s).2.1 (queue s).2.2 x := by
  rw [tab,done,(writes _ _ _).1,if_pos rfl,arrange,readback,recorded]
  change load (queue (played s x)).1 (queue (played s x)).2.1 (queue (played s x)).2.2 x=_
  rw [(held s x).2.2.2.1]

theorem loaded (s : Room) (x y z w : Seat) :
    Executes step (feed x y z w) s (ready s x y z w) ∧ charge (feed x y z w) ⊆ keys ∧
    (ready s x y z w).1=s.1 ∧ tab (ready s x y z w)=load x y z w := by
  have a := insert s x false
  have b := insert (done s x false) y false
  have c := insert (done (done s x false) y false) z false
  have d := insert (done (done (done s x false) y false) z false) w true
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨_,(executes_append step _ _ _ _).mpr ⟨_,a.1,b.1⟩,c.1⟩,d.1⟩,?_,
    d.2.2.trans (c.2.2.trans (b.2.2.trans a.2.2)),?_⟩
  · simp only [feed,charge_append]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset a.2.1 b.2.1) c.2.1) d.2.1
  · rw [ready,close,shift,shift,shift]

end Astra.Feed096
