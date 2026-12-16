/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_TheInputsTestedOneAtATimeOnTheOriginalServedRing
title: One source at a time on the original first ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The setting and query words of compact 097 and Cells151, the split update of 150, and the full-history wrapper of 186.
statement: Hold the second ring fixed. Choose the input and the first eight marks, execute one unmodified native tick and offer a positive test at one selected mark.
-/
import Theorems.Thm_APFSeeker_the_full_paid_original_continuation_domain_needs_eight_bits

set_option autoImplicit false

namespace Seeker.Arity187
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)
open APFSib.EightMarks (cross valueOf step_relabel e4Net_step_is_eightStep)


abbrev Gates := Fin 8 → Bool
abbrev Src := Option (Fin 8)
abbrev Ring := APFPaper5.K1.SideAndRing.St

/-- A single active source, counting the external input as a possible source. -/
def pulse (s : Src) : Ring :=
  (decide (none = s), fun i => decide (some i = s))

def load (a : Bool) (x : Gates) (y : Ring) : LocalWord :=
  (startLeg 0 0).append (setWord94 (a,x) y)

noncomputable def loaded (a : Bool) (x : Gates) (y : Ring) : Room :=
  (home.1,memory94 (a,x) y)

def once (a : Bool) (x : Gates) (y : Ring) : LocalWord :=
  (load a x y).append (.single (tick 0))

def offer (w : LocalWord) (i : Fin 8) : WordFrom Fr gTwo :=
  ⟨gTwo,w.append (readCell (.inr (j 0 i)))⟩

noncomputable def accepts (C : NNReal) (b : Bool) (w : LocalWord) (i : Fin 8) : Prop :=
  profileReading step resource calibration (cap C) gTwo (offer w i) (cls C (launch b)) = true

end Seeker.Arity187
