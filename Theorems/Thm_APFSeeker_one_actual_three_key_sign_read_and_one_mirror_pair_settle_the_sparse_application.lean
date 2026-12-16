/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_one_actual_three_key_sign_read_and_one_mirror_pair_settle_the_sparse_application
title: One executed three key sign test at first contact and its original service exclude the sparse mirror report under every typed continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: One executed three key sign test at first contact and its original service exclude the sparse mirror report under every typed continuation. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_pair_of_mirror_readings_excludes_every_native_output_at_any_clock

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem signedContact216 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Fin 4, atPhase 0 (startAt a.val) 0 ∧
    ∀ (b : Bool) (L : ℕ), 3 ≤ L →
    let w := path a.val 2
    let x := room a.val 2
    let s := gateSeven x
    let whole := w.append (offer s)
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b w x ∧ x.1 = (endpoint 2).1 ∧
    Executes step (offer s) x x ∧ Complete C hr b whole x ∧
    see (placedKnock (cube L) (room a.val 1).1.2) = flight 1 ∧
    (∀ q, sparse L q =
      if cube L q then readKnock true s (sampleRow x q) else sampleRow x q) ∧
    weight (reading (shifted mode) (sparse L)) - weight (reading mode (sparse L)) =
      1024 * Real.sqrt 3 ∧
    (∀ {g : Ctx} (v : Word Fr gTwo g),
      (InClass C gTwo (launch b) ⟨g,whole.append v⟩ ↔
       (∃ y, Executes step v x y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo) ∧
      (∀ y, Executes step v x y →
        weight (reading mode (sampleRow y)) = weight (reading (shifted mode) (sampleRow y)) ∧
        ∀ d : ℂ, d ≠ 0 → reportAt (sampleRow y) id mode ≠ d • reportAt (sparse L) id mode)) := by
  obtain ⟨a,init,cert⟩ := named216 C hc hr
  refine ⟨a,init,?_⟩
  intro b L h w x s whole
  obtain ⟨orig,bill,run,g,_,_,e,t,info,_⟩ := cert b 2
  change x.1 = (endpoint 2).1 at g
  refine ⟨orig,bill,run,g,e,t,by rw [sameGrid]; exact miss h,?_,splitWeight h,?_⟩
  · intro q
    have j : readKnock true s (sampleRow x q) = toC (siteKnock q (x.1.2 site q).1) :=
      (info true q).2.2
    rw [j,sampleRow,g]
    cases c : cube L q <;> simp [sparse,see,placedKnock,c]
  · intro u v
    refine ⟨t.2.2.2.2.2 v,?_⟩
    intro y ev
    have seed : Seeded 0 x.1.2 := by
      rw [g]
      exact anyRun _ (Orbit101.lapRun101 2 served) base
    have eq := (flat (anyRun v ev seed) baseAndShift.1 baseAndShift.2).2
    exact ⟨eq,fun _ n => pairOnly h n eq⟩

end

end Seeker.Mark216
