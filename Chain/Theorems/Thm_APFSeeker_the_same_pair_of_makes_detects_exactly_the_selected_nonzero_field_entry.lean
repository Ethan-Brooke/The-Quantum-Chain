/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_same_pair_of_makes_detects_exactly_the_selected_nonzero_field_entry
title: A common native lower-component make and reference make with both rereads detect the selected field entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: A common native lower-component make and reference make with both rereads detect the selected field entry. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheMovingInterventionAndTwoFixedReadingsAtEachDepth

set_option autoImplicit false
namespace Seeker.Relay212
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
open Complex
open Seeker.Relay211 (seed)
noncomputable section

open APFPaper6.TwoWaysGrid (madeSecondF)
open APFPaper6.TwoWays (gainSecond)

theorem lowerIff (u : Bool) (j : Joint2) :
    TwoWays.firstOpen u (gainSecond false j) ↔ (toC (selectRow u j)).2 ≠ 0 := by
  cases u <;> simp [TwoWays.firstOpen,gainSecond,MarkWorld.partOn,toC,selectRow,Complex.ext_iff]

theorem allowed (u : Bool) (j : Joint2) (s : Bool)
    (h : (if s then (toC (selectRow u j)).1 else (toC (selectRow u j)).2) ≠ 0) :
    TwoWays.secondOpen s j := by
  cases u <;> cases s <;>
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,selectRow,toC,Complex.ext_iff] at h ⊢ <;>
    tauto

theorem requires (k : ℕ) (x : Room) (run : ∃ z, Executes step (test k) x z) : entry k x ≠ 0 := by
  obtain ⟨z,a⟩ := run
  obtain ⟨_,⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩,_,⟨h,_⟩,_⟩ :=
    (executes_append step _ _ _ _).mp a
  change ∃ q, TwoWays.firstOpen (arm k) (madeSecondF (station k) false x.1.2 site q) at h
  obtain ⟨q,h⟩ := h
  by_cases e : q = station k
  · apply (lowerIff (arm k) _).mp
    simpa only [madeSecondF,e,if_true] using h
  cases ha : arm k <;> simp [madeSecondF,e,ha,TwoWays.firstOpen,zeroJ] at h

theorem activates (k : ℕ) (x : Room) (h : entry k x ≠ 0) :
    Executes step (test k) x (detected k x) := by
  refine (executes_append step _ _ _ _).mpr ⟨act (probe k) x,
    ⟨_,⟨?_,rfl⟩,_,⟨?_,rfl⟩,rfl⟩,⟨_,⟨?_,rfl⟩,_,⟨?_,rfl⟩,rfl⟩⟩
  · change ∃ p, TwoWays.secondOpen false (x.1.2 p (station k))
    exact ⟨site,allowed (arm k) _ false h⟩
  · change Function.update x.1.1 (TiedGrid.wayRec false (0,0) (station k) false) true
      (TiedGrid.wayRec false (0,0) (station k) false) = true
    exact Function.update_self _ _ _
  · change ∃ q, TwoWays.firstOpen (arm k) (madeSecondF (station k) false x.1.2 site q)
    refine ⟨station k,?_⟩
    simp only [madeSecondF,if_true]
    exact (lowerIff _ _).mpr h
  · change Function.update (act (probe k) x).1.1 (TiedGrid.wayRec true (0,0) site (arm k)) true
      (TiedGrid.wayRec true (0,0) site (arm k)) = true
    exact Function.update_self _ _ _

theorem testIff (k : ℕ) (x : Room) :
    (∃ z, Executes step (test k) x z) ↔ entry k x ≠ 0 :=
  ⟨requires k x,fun h => ⟨_,activates k x h⟩⟩
end

end Seeker.Relay212
