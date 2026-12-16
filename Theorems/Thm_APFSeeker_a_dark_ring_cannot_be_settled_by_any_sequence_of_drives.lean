/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_a_dark_ring_cannot_be_settled_by_any_sequence_of_drives
title: After all gates go dark no sequence of drive levels can settle the ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: All simultaneous drawings agreeing at the four ordinary held phases and at the ordinary transitions, subject to S. The set consists of three explicitly represented vectors.
statement: Every drive level exchanges the dark state with a state having both signs lit. This invariant excludes any later fixed state for every finite drive sequence.
-/
import Definitions.Def_APFSeeker_AnyReturnToRestUsingOnlyTheInputOfTheRing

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


theorem transitions (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight) :
    APFSib.EightMarks.step w false dark = bright ∧
    APFSib.EightMarks.step w true dark = six ∧
    ∀ b, APFSib.EightMarks.step w b bright = dark ∧
      APFSib.EightMarks.step w b six = dark := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h hs
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

theorem flip (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight)
    (x : Gates) (hx : confined x) (a : Bool) :
    let y := APFSib.EightMarks.step w a x
    confined y ∧ y 3 = !(x 3) ∧ y 7 = !(x 7) := by
  obtain ⟨lo,hi,other⟩ := transitions w h hs
  rcases hx with rfl | rfl | rfl
  · cases a
    · rw [lo]
      exact ⟨Or.inr (Or.inl rfl),rfl,rfl⟩
    · rw [hi]
      exact ⟨Or.inr (Or.inr rfl),rfl,rfl⟩
  · rw [(other a).1]
    exact ⟨Or.inl rfl,rfl,rfl⟩
  · rw [(other a).2]
    exact ⟨Or.inl rfl,rfl,rfl⟩

theorem consDrive (w : Net 8) (x : Gates) (a : Bool) (u : List Bool) :
    follow w x (a :: u) = follow w (APFSib.EightMarks.step w a x) u := by
  cases a <;> rfl

theorem stays (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight)
    (x : Gates) (hx : confined x) (u : List Bool) : confined (follow w x u) := by
  induction u generalizing x with
  | nil => exact hx
  | cons a u ih =>
    rw [consDrive]
    exact ih _ (flip w h hs x hx a).1

theorem noRest (w : Net 8) (h : ordinary w) (hs : HalfTurn w eight)
    (x : Gates) (hx : confined x) : ¬ possibleRest w x := by
  rintro ⟨u,a,e⟩
  have f := (flip w h hs _ (stays w h hs x hx u) a).2.1
  rw [e] at f
  cases v : follow w x u 3 <;> rw [v] at f <;> contradiction

end Seeker.Revive192
