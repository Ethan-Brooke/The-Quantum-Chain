/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_one_sustained_drive_can_be_withdrawn_at_any_update_on_the_original_trial
title: Withdrawal at any update of the actual knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The unbroken prefix of Trace150 and its feedback, then the same ring update under the low drive. The listed cells and full task survive at each cut.
statement: The prefix, the release and each later low cut are complete trials. The positive query retains the same charge and succeeds exactly at the computed gate.
-/
import Definitions.Def_APFSeeker_TheReleaseOfASustainedInputOnTheServedRing

set_option autoImplicit false

namespace Seeker.Withdraw191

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

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)


theorem cutPaid (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (t : ℕ)
    (done : Complete C hr b w s) (lit : ∀ i, value (s.2.1 i) = true) :
    Complete C hr b (w.append (Erase151.bare 0 t)) (cut 0 s t) ∧
    ∀ i, value ((cut 0 s t).2.1 i) = true := by
  refine ⟨addRun C hr b _ _ _ _ done (Erase151.runBare 0 s t)
    (Erase151.cheapBare 0 t) (Trace150.cutTask C hr 0 s t lit done.2.2.1),?_⟩
  rw [Trace150.cutListed]
  exact lit

theorem release (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (t k : ℕ) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0) :
    let p := releaseAt w t
    let q := p.append (commands (waitLow k))
    let z := result (off s t) (waitLow k)
    let x := run (expected 0 t) (waitLow k)
    Complete C hr b (w.append (Erase151.bare 0 t)) (cut 0 s t) ∧
    Complete C hr b p (off s t) ∧ context89 (off s t).2 0 = (false,expected 0 t) ∧
    Complete C hr b q z ∧ context89 z.2 0 = (false,x) ∧
    charge (q.append inspect) = keys ∧
    (InClass C gTwo (launch b) ⟨gTwo,q.append inspect⟩ ↔ x 3 = true) ∧
    (x 3 = true → Complete C hr b (q.append inspect) z) := by
  obtain ⟨high,lit'⟩ := cutPaid C hr b w s t done lit
  obtain ⟨low,lit''⟩ := cutPaid C hr b _ _ 0 high lit'
  have atOff : context89 (off s t).2 0 = (false,expected 0 t) := by
    change context89 (act (feedback 0) (cut 0 s t)).2 0 = _
    rw [Split150.feedbackReading,Trace150.cutReading 0 s 0 hp t]
    rfl
  obtain ⟨d,_,e,_⟩ := Origin188.extend C hr b (releaseAt w t) (off s t) _
    (waitLow k) low lit'' atOff
  obtain ⟨ok,yes,pay⟩ := Cells151.completeRead C hr b _ _ d (.inr (j 0 3))
  have bit : Cells151.bit (result (off s t) (waitLow k)) (.inr (j 0 3)) =
      run (expected 0 t) (waitLow k) 3 :=
    (Timed150.rawGate 0 3 _).trans (congrFun (congrArg Prod.snd e) 3)
  rw [bit] at ok yes
  exact ⟨high,low,atOff,d,e,pay,ok,yes⟩

end Seeker.Withdraw191
