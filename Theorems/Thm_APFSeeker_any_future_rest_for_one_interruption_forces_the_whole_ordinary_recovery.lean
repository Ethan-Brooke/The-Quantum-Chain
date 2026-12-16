/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_any_future_rest_for_one_interruption_forces_the_whole_ordinary_recovery
title: The possibility of any rest forces recovery from both starts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Pass 191's merger and recovery laws, with the invariant of the three dark or simultaneously bright states.
statement: Even one sign unchanged for one update after some drive continuation from just the first interrupted start forces every original contact. A fixed point under either input also suffices. No phase, deadline, or recovery word need be prescribed.
-/
import Theorems.Thm_APFSeeker_a_dark_ring_cannot_be_settled_by_any_sequence_of_drives

set_option autoImplicit false

namespace Seeker.Revive192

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

open Seeker.Withdraw191 (pulse respond oppositeStart joined waitLow)
open APFSib.EightMarks (MeetsAll)


theorem nextHigh (w : Net 8) (h : ordinary w) :
    respond w (eight 0) [1,1,1,1] = eight 1 := by
  have x := (h 0).2 3
  have e : APFSib.EightMarks.run e4Net (inputAt (0+1)) (eight 0) ((3 : Fin 4).val+1) =
      eight 1 := by decide +kernel
  exact x.trans e

theorem anyRest (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight) :
    possibleRest w (predict w (pulse 2)) ↔ predict w (pulse 2) 3 = true := by
  constructor
  · intro avail
    cases on : predict w (pulse 2) 3 with
    | true => rfl
    | false =>
      have hx : confined (predict w (pulse 2)) :=
        Or.inl ((Withdraw191.mergeLaw w h hs).2 on)
      exact (noRest w h hs _ hx avail).elim
  · intro on
    have settled : follow w (predict w (pulse 2)) [true,true,true,true] = eight 1 :=
      ((Withdraw191.resumeLaw w h hs).mp on).1.trans (nextHigh w h)
    refine ⟨[true,true,true,true],true,?_⟩
    rw [settled]
    exact (h 1).1

theorem moment (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight) :
    (∃ (u : List Bool) (a : Bool),
       let x := follow w (predict w (pulse 2)) u
       APFSib.EightMarks.step w a x 3 = x 3) ↔
      possibleRest w (predict w (pulse 2)) := by
  constructor
  · rintro ⟨u,a,eq⟩
    apply (anyRest w h hs).mpr
    cases on : predict w (pulse 2) 3 with
    | true => rfl
    | false =>
      have hx : confined (predict w (pulse 2)) :=
        Or.inl ((Withdraw191.mergeLaw w h hs).2 on)
      have f := (flip w h hs _ (stays w h hs _ hx u) a).2.1
      have bad := eq.symm.trans f
      cases v : follow w (predict w (pulse 2)) u 3 <;> rw [v] at bad <;> contradiction
  · rintro ⟨u,a,e⟩
    exact ⟨u,a,congrFun e 3⟩

theorem recoverBoth (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight) :
    (possibleRest w (predict w (pulse 2)) ↔ ∀ i, e4Net i ⊆ w i) ∧
    (possibleRest w (predict w (pulse 2)) ↔
      respond w (respond w (eight 0) (pulse 2)) [1,1,1,1] = respond w (eight 0) [1,1,1,1] ∧
      respond w (respond w (eight 2) (pulse 2)) [1,1,1,1] = respond w (eight 2) [1,1,1,1]) :=
  ⟨(anyRest w h hs).trans (Withdraw191.containsOriginal w h hs),
    (anyRest w h hs).trans (Withdraw191.resumeLaw w h hs)⟩

end Seeker.Revive192
