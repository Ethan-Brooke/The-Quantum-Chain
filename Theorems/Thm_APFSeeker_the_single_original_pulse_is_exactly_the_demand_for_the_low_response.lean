/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_the_single_original_pulse_is_exactly_the_demand_for_the_low_response
title: Agreement with one original admission answer is equivalent to the full low response
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: B01 at the supplied B06 launch and the actual 188 continuation reading. Ordinary labelled candidates preserve the common half turn.
statement: The short question determines the response to the turned pair at every low depth. The longer question fixes the whole wiring. The admissibility premise for each positive answer is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_answers_and_the_drive_alone_recover_the_held_cut

set_option autoImplicit false

namespace Seeker.Source190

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
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)


open Seeker.Origin188 (probeAt result commands inspect)

theorem demand (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0)
    (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight) :
    ((InClass C gTwo (launch b) ⟨gTwo,probeAt n [1,0,0] []⟩ ↔
        predict w [1,0,0] 3 = true) ↔
      ∀ k, predict w (afterTurn k) = run (eight 0) (afterTurn k)) ∧
    ((InClass C gTwo (launch b) ⟨gTwo,probeAt n returnTest []⟩ ↔
        predict w returnTest 3 = true) ↔ w = e4Net) := by
  have short := (unlike C hc hr b n hp [1,0,0] (Or.inl rfl)).1.2.1
  have long := (unlike C hc hr b n hp returnTest (Or.inr rfl)).1.2.1
  rw [show InClass C gTwo (launch b) ⟨gTwo,probeAt n [1,0,0] []⟩ = True from eq_true short,
    show InClass C gTwo (launch b) ⟨gTwo,probeAt n returnTest []⟩ = True from eq_true long]
  simp only [true_iff]
  exact ⟨sameResponse w h hs,oneQuestion w h hs⟩

theorem flight (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0)
    (u : List (Fin 3)) :
    let z := result s u
    let p := w.append (commands u)
    Complete C hr b p z ∧ context89 z.2 0 = (false,run (eight 0) u) ∧
    charge (p.append inspect) = keys ∧
    (InClass C gTwo (launch b) ⟨gTwo,p.append inspect⟩ ↔ run (eight 0) u 3 = true) := by
  obtain ⟨d,_,x,_,_,_⟩ := Origin188.extend C hr b w s (eight 0) u done lit hp
  obtain ⟨ok,_,pay⟩ := Cells151.completeRead C hr b _ _ d (.inr (j 0 3))
  have bit : Cells151.bit (result s u) (.inr (j 0 3)) = run (eight 0) u 3 :=
    (Timed150.rawGate 0 3 _).trans (congrFun (congrArg Prod.snd x) 3)
  rw [bit] at ok
  exact ⟨d,x,pay,ok⟩

end Seeker.Source190
