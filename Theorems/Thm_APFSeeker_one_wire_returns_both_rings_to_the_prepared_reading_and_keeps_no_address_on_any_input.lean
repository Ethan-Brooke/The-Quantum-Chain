/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_one_wire_returns_both_rings_to_the_prepared_reading_and_keeps_no_address_on_any_input
title: A common native wire with empty ledger restores the complete source reading and the paid profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: A common native wire with empty ledger restores the complete source reading and the paid profile. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_RawFormProbesAndTheZeroRecordReturnOfTheTwoRings

set_option autoImplicit false

namespace Seeker.Raw280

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
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem logic (a b : Bool) :
    (a || !(!(a || !b))) = (a || !b) := by
  cases a <;> cases b <;> rfl

/-- Preservation on every possible raw memory, including outside the trial. -/
theorem untouched (m : Memory) (i : Fin 2) :
    side i (runWire twoModulators.dims foldWire m) = side i m := by
  fin_cases i
  · exact logic (value (m.1 0)) (value (m.2 0))
  · exact logic (value (m.1 1)) (value (m.2 9))

theorem free : charge foldWord = ∅ := by
  classical
  have no : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators foldWire) = ∅ := by
    rw [APFMark.Words.keptFrag]
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨_,_,hi,m,h⟩ := Finset.mem_filter.mp e
    exact h (untouched m i)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators foldWire)) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators foldWire)).map (inrE gTwo) = ∅
  rw [no,Finset.map_empty]

theorem low (a b : Form) (ha : value a = true) :
    value (Form.cross (Form.beside a (.cross b))) = false := by
  change (!(value a || !value b)) = false
  rw [ha]
  rfl

theorem atZero (s : Room) (own : ∀ i, value (s.2.1 i) = true) :
    paired (folded s) (0,0) := by
  have r := roomPair s own
  constructor
  · refine Eq.trans (b := context89 (source s).2 0) ?_ r.1
    apply Prod.ext
    · exact (low _ (s.2.2 0) (own 0)).trans (congrArg Bool.not (own 0)).symm
    · funext i
      fin_cases i <;> rfl
  · refine Eq.trans (b := context89 (source s).2 1) ?_ r.2
    apply Prod.ext
    · exact (low _ (s.2.2 9) (own 1)).trans (congrArg Bool.not (own 1)).symm
    · funext i
      fin_cases i <;> rfl

theorem folding (s : Room) : Executes step foldWord s (folded s) :=
  ⟨folded s,⟨trivial,rfl⟩,rfl⟩

variable {C : NNReal} {hr : Respects C} {b : Bool} {w u v : LocalWord} {s x y : Room}

theorem foldPaid {p : Pair} (h : served C hr b w s p) :
    served C hr b (w.append foldWord) (folded s) (0,0) := by
  have old : charge foldWord ⊆ keys := by rw [free]; exact Finset.empty_subset _
  have same : (folded s).2.1 = s.2.1 := by
    funext i
    fin_cases i <;> rfl
  have own : ∀ i, value ((folded s).2.1 i) = true := by
    rw [same]
    exact h.2.1
  have task := Series150.keepsTask C hr s (folded s) rfl own h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 (folding s) old task,own,atZero s h.2.1⟩

theorem equalAtZero (a : served C hr b u x (0,0)) (d : served C hr b v y (0,0))
    (e : x.1 = y.1) : joined C hr b u v x y := by
  apply sameFuture C hr b u v x y a.1 d.1
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  refine ⟨e,fun i => (a.2.1 i).trans (d.2.1 i).symm,Profile186.cells x y ?_⟩
  intro i
  fin_cases i
  · exact a.2.2.1.trans d.2.2.1.symm
  · exact a.2.2.2.trans d.2.2.2.symm

end Seeker.Raw280
