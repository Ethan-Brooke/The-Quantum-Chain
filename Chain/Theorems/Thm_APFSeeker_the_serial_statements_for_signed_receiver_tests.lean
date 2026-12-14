/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_serial_statements_for_signed_receiver_tests
title: Serial in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Serial161.lean and its original source and build records.
statement: On the named calibrations the two positive offers label equality and disagreement of the old rectangle signs, respectively.
-/
import Definitions.Def_APFSeeker_TheSerialForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Serial161

open APFPaper1.Continuation APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFPaper6.TwoWaysGrid (openFirstAt madeFirstF)

open APFOne.OccupiedFlight (charge)

open Seeker.Trial142 (served)

open Seeker.TrialField140 (liftRoom)

open Seeker.Patterns139 (links)

open Seeker.Ledger161 (paid port whole)

open Seeker.Word161 (key active terminal)

private theorem linksAt (A : ℤ → ℤ → ZMod 4) (k : Fin 2) : (cut A k).1.2.1 = links A := by
  have carry (t : StQ (Trial142.context 14)) : (Word160.atSecond .across t).1.2.1 = t.1.2.1 := rfl
  exact (carry _).trans (RouteField160.sameLinks .across (base A k))

private theorem secondOpens (A : ℤ → ℤ → ZMod 4) (k : Fin 2)
    (h₁ : Rect616.vertical (links A) 2 0 0 ≠ 0) (h₂ : Rect616.vertical (links A) 4 (-4) 0 ≠ 0) :
    openFirstAt (Word160.detector .across) false (cut A k).1.1.2 := by
  let z := base A k
  have h := (Trial148.guard A k).mpr h₁
  have hp := RouteField160.opens .across (Receiver148.cut z) h
  exact (RouteField160.guarded .across A _ (RouteField160.sameLinks .across z) hp).mpr h₂

/-- A field guard for the concrete propagation from the old make is also
the native guard reached by continuing the finished pass 160 word. -/
theorem guardAt (A : ℤ → ℤ → ZMod 4) (k : Fin 2) (n : Nat) (p : V3) (answer : Prop)
    (h₁ : Rect616.vertical (links A) 2 0 0 ≠ 0) (h₂ : Rect616.vertical (links A) 4 (-4) 0 ≠ 0)
    (response : ∀ f, openFirstAt p false
      (Impulse161.runField (links A) ([2,0] ++ Clock161.axes n) (madeFirstF (Word160.detector .across) false f)) ↔
        openFirstAt (Word160.detector .across) false f ∧ answer) :
    active n p false (between A k) ↔ answer := by
  change openFirstAt p false (Trial142.reached n (Word160.terminal .across (cut A k))).1.1.2 ↔ _
  rw [Clock161.continued,linksAt]
  exact (response _).trans (and_iff_right (secondOpens A k h₁ h₂))

theorem bind (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (A : ℤ → ℤ → ZMod 4)
    (b : Bool) (k : Fin 2) (n : Nat) (p : V3) (answer : Prop)
    (h₁ : Rect616.vertical (links A) 2 0 0 ≠ 0) (h₂ : Rect616.vertical (links A) 4 (-4) 0 ≠ 0)
    (fresh : Word161.addr n p false ∉ Ledger160.seven .across)
    (guardAtCut : active n p false (between A k) ↔ answer) :
    Record C hr A b k n p answer := by
  obtain ⟨old,service,serviceAd,_,_,_,_,_,_,run,spent,_,ad,keep⟩ :=
    Trial160.named C hc hr b k .across A h₁
  have good : RouteField160.reading .across (links A) ≠ 0 := h₂
  have prior := (run _).mpr ⟨good,rfl⟩
  obtain ⟨task,l,r,_⟩ := keep good
  obtain ⟨exec,keys,bill,admitted,future⟩ := Ledger161.extend C hr k n p false
    (Observation160.launch A b) (between A k) prior spent task l r fresh
  exact ⟨old,service,serviceAd,prior,ad.trans (and_iff_right good),
    fun t => (exec t).trans (and_congr_left fun _ => guardAtCut),keys,bill,
    admitted.trans (and_congr_left fun _ => guardAtCut),fun h => future (guardAtCut.mpr h)⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (flipped b : Bool) (k : Fin 2) (offer : Bool) :
    Record C hr (Input161.pattern flipped) b k 10 (port offer) (offer = flipped) := by
  have first := Input161.first flipped
  have second := Input161.second flipped
  apply bind C hc hr _ b k 10 (port offer) _ first second (Ledger161.fresh offer)
  apply guardAt _ k 10 (port offer) _ first second
  have order : ([2,0] ++ Clock161.axes 10) = Basis161.axes := by decide
  have endpoint : port offer = Basis161.dst offer := by cases offer <;> rfl
  rw [order,endpoint]
  cases flipped with
  | false => exact Calibration161.guard false offer
  | true => exact Calibration161.guard true offer

/-- On the named calibrations the two positive offers label equality and
disagreement of the old rectangle signs, respectively. -/
theorem readsOldSigns (flipped offer : Bool) :
    offer = flipped ↔
      (offer = false ↔ Rect616.vertical (Input161.table flipped) 2 0 0 =
        Rect616.vertical (Input161.table flipped) 4 (-4) 0) := by
  rw [Input161.signedIff]
  cases flipped <;> cases offer <;> decide

end Seeker.Serial161
