/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_same_two_original_actions_are_exclusive_at_each_end_of_the_middle_flight
title: The listed mark and the home writer are complementary on both visits
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3, original APFOne fragments.
status: Original supplied world, two instrumented depths, fixed pair of positive actions.
statement: The first operation is uniquely enabled in the same offered pair at either depth. One common marked flight later the opposite operation alone runs. Every successful service supplies the initial mark.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheRepeatedPairOfMarkReadAndHomeWriteOnTheOriginalGrid
import Theorems.Thm_APFSeeker_the_two_native_guards_return_the_named_joint_with_its_original_protocol_and_full_future_bill

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Offer115

open APFPaper6.TwoWaysGrid (gainPair zeroJ onlyAtJ tickSecond)
open APFPaper6.MarkGrid (tickField behind ahead)
open APFPaper6.MarkWorld (relay)

theorem runStamp (last : Bool) (r : Room) : Executes step (stamp last) r (mark last r) := by
  have redraw : runWire _ (wire last) r.2 = (mark last r).2 := by
    apply Prod.ext
    · funext i; fin_cases i <;> cases last <;> rfl
    · funext j; fin_cases j <;> rfl
  exact ⟨mark last r,⟨trivial,Prod.ext rfl redraw.symm⟩,rfl⟩

theorem runStride (r : Room) : Executes step stride r (advance r) :=
  (executes_append step _ _ _ _).2 ⟨_,(lapRuns91 _ _).1.2 rfl,runStamp false _⟩

theorem reachFirst (b : Bool) (y : Room) : Executes step (outward b) y (first b y) := by
  refine (executes_append step _ _ _ _).2 ⟨_,runStamp false _,?_⟩
  cases b
  · exact runStride _
  · exact (executes_append step _ _ _ _).2 ⟨_,runStride _,runStride _⟩

/-- No condition on either ring or either listed cell of the input. -/
theorem keeperArms {x y : Room} (run : Executes step sameWord.val.2 x y) :
    value (y.2.1 0) = true := by
  obtain ⟨_,_,w,_,kept⟩ := (executes_append step Seeker.Coupling.motion (writeServe site) x y).1 run
  obtain ⟨_,endEq⟩ := (ServingMotion.executes_iff site w y).1 kept
  rw [endEq]
  change value (drawCell twoModulators.dims w.2
    (.beside (embed (marksAt twoModulators Finset.univ 0)) (.var 0))) = true
  rw [show marksAt twoModulators Finset.univ 0 = marked from by simp [marksAt,APFMark.Listed.marksAt]]
  rfl

/-- A single three-tick flight from a served field leaves nothing at home. -/
theorem oneDark {x y : Room} (run : Executes step sameWord.val.2 x y) :
    (move91 y).1.2 site site = zeroJ := by
  obtain ⟨j,loc,_,_⟩ := Seeker.Home100.servedShape run
  change tickSecond 0 (tickSecond 2 (tickSecond 1 y.1.2)) site site = _
  rw [loc]
  simp [tickSecond,tickField,relay,onlyAtJ,site,ahead,behind,zeroJ]

/-- All marks at the first cut are native outputs. The writer competes directly with a read. -/
theorem firstOnly {x y : Room} (run : Executes step sameWord.val.2 x y) (b a : Bool) :
    runs (gate a) (first b y) ↔ a = b := by
  have live := (Seeker.Home100.captureTwo run).1
  have pos := keeperArms run
  cases a <;> cases b
  · change (!(!(value (y.2.1 0)))) = true ↔ false = false
    simp [pos]
  · change (!(!(!(value (y.2.1 0))))) = true ↔ false = true
    simp [pos]
  · change gainPair false ((move91 y).1.2 site site) ≠ zeroJ ↔ true = false
    rw [oneDark run]
    exact iff_of_false (fun h => h rfl) (by decide)
  · exact iff_of_true live rfl

/-- The first writer, when it runs, is the original calibrated home capture. -/
theorem captured {x y : Room} (run : Executes step sameWord.val.2 x y) :
    (act (gate true) (first true y)).1 = (state zeroGain y).1 :=
  show (act (writer site) (room101 2 y)).1 = _ from
    congrArg Prod.fst (Seeker.Home100.captureTwo run).2.symm

theorem scaledFlight (y : Room) :
    (move91 (state zeroGain y)).1 = (state zeroGain (move91 y)).1 :=
  Prod.ext rfl (Seeker.Home100.scaleLap zeroGain y.1.2)

/-- After either first event, exactly the other event is enabled at the next encounter. -/
theorem secondOnly {x y : Room} (run : Executes step sameWord.val.2 x y) (b d : Bool) :
    runs (gate d) (middle b y) ↔ d = !b := by
  have pos := keeperArms run
  cases d <;> cases b
  · change (!(!(!(value (y.2.1 0))))) = true ↔ false = true
    simp [pos]
  · change (!(!(!(!(value (y.2.1 0)))))) = true ↔ false = false
    simp [pos]
  · exact iff_of_true (Seeker.Home100.captureTwo run).1 rfl
  · have g : (middle true y).1 = (state zeroGain (move91 y)).1 := by
      refine Eq.trans ?_ (scaledFlight y)
      exact congrArg (fun v => (move91 (v,y.2)).1) (captured run)
    change gainPair false ((middle true y).1.2 site site) ≠ zeroJ ↔ true = false
    rw [g]
    change gainPair false (CornerScalar.joint zeroGain ((move91 y).1.2 site site)) ≠ zeroJ ↔ _
    rw [oneDark run]
    exact iff_of_false (fun h => h rfl) (by decide)

/-- The grid is the correct predecessor at its actual nonzero gain. -/
theorem predecessor {x y : Room} (run : Executes step sameWord.val.2 x y) (b : Bool) :
    (returned b y).1 = (state zeroGain (room101 (previous102 b) y)).1 := by
  cases b
  · exact captured run
  · refine Eq.trans ?_ (scaledFlight y)
    exact congrArg (fun v => (move91 (v,y.2)).1) (captured run)

end Seeker.Offer115
