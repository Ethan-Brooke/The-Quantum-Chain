/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_the_two_native_outputs_announce_complementary_answers_on_held_marks
title: The two native outputs announce complementary answers on held marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: The two native outputs announce complementary answers on held marks. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeekerTwoPositivePortsAfterOneOfTwoHeldKnocks

set_option autoImplicit false

namespace Seeker.Track294

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem cost : charge sense ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators contact)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Dispatch.wireCost contact

theorem unaltered (s : Room) :
    (shown s).2.1 = s.2.1 ∧ put true (shown s) = finish s := by
  constructor
  · funext i
    fin_cases i <;> rfl
  · refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;> rfl

theorem bothPorts (h : paired s a) :
    Cells151.bit (shown s) (site 0) = bit a ∧
    Cells151.bit (shown s) (site 1) = !bit a := by
  let l := Cells151.bit (flags s) (site 0)
  let r := Cells151.bit (flags s) (site 1)
  change (!(!l || !r)) = bit a ∧ (!!(!l || !r)) = !bit a
  unfold l r
  rw [(outputs h).1,(outputs h).2]
  unfold bit
  cases firstB a <;> cases secondB a <;> decide

theorem portIff (h : paired s a) (t : Bool) :
    Cells151.bit (shown s) (port t) = true ↔ t = bit a := by
  obtain ⟨l,r⟩ := bothPorts h
  cases t <;> simp only [port, Bool.false_eq_true, if_false, if_true,l,r]
  · cases bit a <;> decide
  · exact eq_comm

end Seeker.Track294
