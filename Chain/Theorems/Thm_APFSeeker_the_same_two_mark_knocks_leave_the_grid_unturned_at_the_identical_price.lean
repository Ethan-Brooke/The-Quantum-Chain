/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_the_same_two_mark_knocks_leave_the_grid_unturned_at_the_identical_price
title: The control repeats the same mark changes with the same keys while the product stays unturned
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: The control repeats the same mark changes with the same keys while the product stays unturned. The assembly is mathematical.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourJointSheetsAndTheMarksOnlyControl

set_option autoImplicit false

namespace Seeker.Sheets224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)


open Seeker.First224
open Seeker.Homes223 (retag restore spectator)

theorem quietRuns (tag : Bool) (s : Room) (bitOn : s.1.1 (key true) = true) :
    Executes step (quiet tag) s (still tag s) := by
  have rd : Executes step (asked true) s s := ⟨s,⟨bitOn,rfl⟩,rfl⟩
  apply (executes_append step _ _ _ _).mpr
  refine ⟨after 0 (after 1 s),?_,Homes223.three (spectator tag) _⟩
  apply (executes_append step _ _ _ _).mpr
  refine ⟨after 1 s,?_,Knock132.nativeRuns 0 _⟩
  exact (executes_append step _ _ _ _).mpr ⟨s,rd,Knock132.nativeRuns 1 _⟩

theorem quietCost (tag : Bool) : charge (quiet tag) = charge (kick true tag) := by
  rw [quiet,charge_append,charge_append,charge_append,readCost,
    Knock132.nativeCharge,Knock132.nativeCharge,restore,charge_append,charge_append,
    Knock132.nativeCharge,Homes223.cost]
  cases tag <;> decide

theorem controlRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a tag : Bool) (m : Memory) :
    Executes step (control a tag) (FirstPairRecord.start site b m) (witness a tag m) ∧
      charge (control a tag) = used a := by
  have live : (ready (normalized a m)).1.1 (key true) = true := by
    change Function.update (cut a m).1.1 (key true) true (key true) = true
    exact Function.update_self ..
  constructor
  · apply (executes_append step _ _ _ _).mpr
    refine ⟨cut a m,stageRun C hc hr b a m,?_⟩
    exact (executes_append step _ _ _ _).mpr
      ⟨ready (normalized a m),(executes_append step _ _ _ _).mpr
        ⟨_,available m a,(Held094.setMemory94 _ _ _).1⟩,quietRuns tag _ live⟩
  · rw [← (paid a tag).1]
    simp only [control,path,drive,charge_append,quietCost]

theorem sameMarks (tag : Bool) (s : Room) :
    turned tag s = CornerScalar.state (0,1) (still tag s) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change turnField s.1.2 = CornerScalar.field (0,1) s.1.2
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [CornerScalar.field,CornerScalar.joint,CornerScalar.num,turnField,turnJ,
      turnInPlace,qmul,uTurn,TwoWays.cmul]

theorem allWords {t : Ctx} (u : Word Fr gTwo t) (a tag : Bool) (m : Memory) :
    (∃ z, Executes step u (finish a tag m) z) ↔ ∃ z, Executes step u (witness a tag m) z := by
  rw [finish,sameMarks]
  exact CornerScalar.word (0,1) (by decide) u _

theorem distinct (a tag : Bool) (m : Memory) :
    headValue (witness a tag m) = ⟨32,0⟩ ∧ headValue (finish a tag m) = ⟨0,32⟩ := by
  have k : (normalized a m).1.2 site remote =
      ((⟨32,0,0,0⟩,⟨0,0,0,0⟩) : TwoWays.Joint2) := by
    rw [normalizedField,Split146.product]
    rfl
  simp only [headValue,witness,still,ready,finish,turned,turnField,k]
  exact ⟨trivial,rfl⟩

end Seeker.Sheets224
