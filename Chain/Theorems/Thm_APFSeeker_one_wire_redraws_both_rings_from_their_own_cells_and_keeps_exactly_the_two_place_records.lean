/-
APF Foundation Ledger — private research, Seeker 279
name: APFSeeker_one_wire_redraws_both_rings_from_their_own_cells_and_keeps_exactly_the_two_place_records
title: A fixed redraw from the two own forms restores a held source with the same paid places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 278 and the original joined world, wires, held pair and clock laps on master d43787a4.
statement: A fixed redraw from the two own forms restores a held source with the same paid places. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneWireForTheCommonStartAndReturnOfTheTwoOriginalRings
import Theorems.Thm_APFSeeker_both_order_experiments_separate_whole_continuations_on_identical_traveling_grids

set_option autoImplicit false

namespace Seeker.Source279

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem draws (s : Memory) : runWire twoModulators.dims redraw s = layout s.1 := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext j
    fin_cases j <;> rfl

theorem runs (s : Room) : Executes step resetWord s (source s) :=
  ⟨source s, ⟨trivial,Prod.ext rfl (draws s.2).symm⟩,rfl⟩

theorem usesOldKeys : charge resetWord ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators redraw)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost redraw

/-- A charge already covered by the prefix is still a charge. -/
theorem places : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators redraw) = Finset.univ := by
  classical
  ext i
  rw [APFMark.Words.keptFrag,Finset.mem_filter]
  refine ⟨fun a => a.1,fun hi => ⟨hi,rfl,i.isLt,?_⟩⟩
  refine ⟨((fun _ => Form.blank),fun _ => Form.blank),?_⟩
  fin_cases i <;> decide +kernel

theorem charged : charge resetWord = Finset.univ.map (inrE gTwo) := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators redraw)) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators redraw)).map (inrE gTwo) = _
  rw [places]

theorem roomPair (s : Room) (own : ∀ i, value (s.2.1 i) = true) :
    paired (source s) (0,0) := by
  have lo (i : Fin 2) : value (Form.cross (s.2.1 i)) = false := by
    change (!value (s.2.1 i)) = false
    exact congrArg Bool.not (own i)
  constructor
  · change APFMark.Inside.readsCell (APFMark.Inside.firstOf (layout s.2.1)) = (false,eight 0)
    apply Prod.ext
    · exact lo 0
    · funext j
      fin_cases j <;> first | exact own 0 | exact lo 0
  · change APFMark.Inside.readsCell (APFMark.Inside.secondOf (layout s.2.1)) = (false,eight 0)
    apply Prod.ext
    · exact lo 1
    · funext j
      fin_cases j <;> first | exact own 1 | exact lo 1

theorem resetPaid {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord}
    {s : Room} {a : Pair} (h : served C hr b w s a) :
    served C hr b (w.append resetWord) (source s) (0,0) := by
  have task := Series150.keepsTask C hr s (source s) rfl h.2.1 h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 (runs s) usesOldKeys task,h.2.1,roomPair s h.2.1⟩

end Seeker.Source279
