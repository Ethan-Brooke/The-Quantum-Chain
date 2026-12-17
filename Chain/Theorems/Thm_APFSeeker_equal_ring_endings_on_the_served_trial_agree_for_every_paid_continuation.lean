/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_equal_ring_endings_on_the_served_trial_agree_for_every_paid_continuation
title: Merging the opposite preparations on the original continuation domain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The two opposite starts are reached by original operations. The same subsequent word acts on each start. The other ring, listed marks, book and field retain their readings.
statement: An equality of the eight ending readings at low input gives equality of original B01 classes and of every spent-prefix admission answer for these two trials.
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


open Seeker.Sign189 (finish words travel)

theorem sameFuture (C : NNReal) (hr : Respects C) (b : Bool)
    (w v : LocalWord) (s t : Room)
    (a : Complete C hr b w s) (d : Complete C hr b v t)
    (eq : cls C s = cls C t) : joined C hr b w v s t := by
  have e := Profile186.toSpent C _ _ eq
  refine ⟨a,d,eq,e,?_⟩
  intro q
  have u := Cells151.fromPrefix C _ s w a.1 a.2.2.2.1
  have r := Cells151.fromPrefix C _ t v d.1 d.2.2.2.1
  exact iff_of_eq (congrFun (u.trans (e.trans r.symm)) q)

theorem prepare (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0) :
    let t := result s oppositeStart
    Complete C hr b (w.append (commands oppositeStart)) t ∧
    (∀ i, value (t.2.1 i) = true) ∧ atPhase 0 t 2 ∧
    t.1 = s.1 ∧ t.2.1 = s.2.1 ∧ context89 t.2 1 = context89 s.2 1 := by
  obtain ⟨a,l,e,g,r,o⟩ := Origin188.extend C hr b w s (eight 0) oppositeStart done lit hp
  have z : run (eight 0) oppositeStart = eight 2 := by decide +kernel
  rw [z] at e
  exact ⟨a,l,e,g,r,o⟩

theorem joinWide (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0)
    (u : List (Fin 3)) (eq : travel (eight 0) u = travel (eight 2) u) :
    joined C hr b (w.append (words u))
      ((w.append (commands oppositeStart)).append (words u))
      (finish s u) (finish (result s oppositeStart) u) := by
  obtain ⟨p,l,e,g,r,o⟩ := prepare C hr b w s done lit hp
  obtain ⟨a,_,x,g₁,r₁,o₁⟩ := Sign189.extend C hr b w s (eight 0) u done lit hp
  obtain ⟨d,_,y,g₂,r₂,o₂⟩ := Sign189.extend C hr b _ _ (eight 2) u p l e
  have both : ∀ k, context89 (finish s u).2 k =
      context89 (finish (result s oppositeStart) u).2 k := by
    intro k
    fin_cases k
    · exact x.trans ((congrArg (fun z => (false,z)) eq).trans y.symm)
    · exact o₁.trans (o₂.trans o).symm
  refine sameFuture C hr b _ _ _ _ a d ?_
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  exact ⟨g₁.trans (g₂.trans g).symm,
    fun i => congrArg value (congrFun (r₁.trans (r₂.trans r).symm) i),
    Profile186.cells _ _ both⟩

theorem joinOriginal (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) (hp : atPhase 0 s 0)
    (u : List (Fin 3)) (eq : run (eight 0) u = run (eight 2) u) :
    joined C hr b (w.append (commands u))
      ((w.append (commands oppositeStart)).append (commands u))
      (result s u) (result (result s oppositeStart) u) := by
  obtain ⟨p,l,e,_⟩ := prepare C hr b w s done lit hp
  have a := (Origin188.extend C hr b w s (eight 0) u done lit hp).1
  have d := (Origin188.extend C hr b _ _ (eight 2) u p l e).1
  refine sameFuture C hr b _ _ _ _ a d ?_
  have z : run (eight 0) oppositeStart = eight 2 := by decide +kernel
  have f : run (eight 0) u = run (eight 0) (oppositeStart ++ u) := by
    rw [run,run,List.foldl_append]
    exact eq.trans (congrArg (fun x => run x u) z.symm)
  have h := Origin188.sameClass C s hp _ _ f
  simpa only [result,List.foldl_append] using h

end Seeker.Withdraw191
