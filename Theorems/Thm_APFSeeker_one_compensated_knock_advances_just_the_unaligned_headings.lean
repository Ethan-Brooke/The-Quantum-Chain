/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_one_compensated_knock_advances_just_the_unaligned_headings
title: One compensated knock advances just the unaligned headings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: One compensated knock advances just the unaligned headings. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeekerHomeReferenceAndCompensatedKnock

set_option autoImplicit false

namespace Seeker.Home293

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem untargeted (s : Room) :
    (prestate s).2.1 = s.2.1 ∧ context89 (prestate s).2 0 = context89 s.2 0 ∧
    (context89 (prestate s).2 1).2 = (context89 s.2 1).2 := by
  refine ⟨?_,Prod.ext rfl ?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem drive (h : paired s a) :
    (context89 (prestate s).2 1).1 = !(Interface149.input (advance a.2)) := by
  have d : value (s.2.2 9) = Interface149.input a.2 := congrArg Prod.fst h.2
  obtain ⟨e,f,u,v⟩ := onPins h
  let X := fun x y : Bool => (!(!x || !(!y))) || (!(!(!x) || !y))
  change X (value (s.2.2 9)) (!(value (s.2.2 13) || value (s.2.2 17))) = _
  rw [d,u,v]
  clear h d u v e f
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem action (h : paired s a) : paired (result s) (a.1,advance a.2) := by
  refine ⟨?_,?_⟩
  · unfold Prepare150.atPhase result
    rw [keepOther _ 0 1 (by decide),(untargeted s).2.1]
    exact h.1
  · have v : (context89 s.2 1).2 = eight a.2 := congrArg Prod.snd h.2
    have t : context89 (prestate s).2 1 = (!(Interface149.input (advance a.2)),eight a.2) :=
      Prod.ext (drive h) ((untargeted s).2.2.trans v)
    change context89 (Knock132.afterMem 1 (prestate s).2) 1 = _
    rw [Knock132.contextAction, APFOccupant.RingWords.knockAtCtx, Function.update_self,t]
    clear h t v
    rcases a with ⟨i,j⟩
    revert i j
    decide +kernel

end Seeker.Home293
