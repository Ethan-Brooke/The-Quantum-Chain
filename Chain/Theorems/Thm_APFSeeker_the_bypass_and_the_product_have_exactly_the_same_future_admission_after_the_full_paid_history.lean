/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_the_bypass_and_the_product_have_exactly_the_same_future_admission_after_the_full_paid_history
title: Neither original word admission nor a paid suffix distinguishes the bypass from the matched flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: Neither original word admission nor a paid suffix distinguishes the bypass from the matched flight.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_transmits_either_way_and_does_not_force_the_joint_reading

set_option autoImplicit false

namespace Seeker.Dual238

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)

theorem quarterGrid (F : JField) :
    CornerScalar.field (0,1) F = APFOne.turnField F := by
  funext p q
  simp [CornerScalar.field,CornerScalar.joint,CornerScalar.num,APFPaper6.TwoWays.cmul,
    APFOne.turnField,turnJ,uTurn,APFPaper6.TurnRule3.turnInPlace,APFPaper6.TurnRule3.qmul]

theorem runsIff (s : Room) {d : Ctx} (u : Word Fr gTwo d) (n : ℕ) :
    (∃ v, Executes step u ((s.1.1,APFOne.turnField^[n] s.1.2),s.2) v) ↔
      ∃ v, Executes step u s v := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← quarterGrid]
    exact (CornerScalar.word (0,1) (by decide) u
      ((s.1.1,APFOne.turnField^[n] s.1.2),s.2)).trans ih

theorem finishOrbit (k j : Fin 2) (a b : Signs) (s : Room) :
    let y := finish false (landed k j a b true s)
    let z := finish false (landed k j a b false s)
    y = ((z.1.1,APFOne.turnField^[clicks b] z.1.2),z.2) := by
  intro y z
  have mem := sameReceiver k j a b s
  refine Prod.ext (Prod.ext mem.2.1 ?_) (congrArg (runWire twoModulators.dims
    (storeWire none)) mem.1)
  change (adjust k true (harbor j a s) (clicks b)).1.2 =
    APFOne.turnField^[clicks b] (landed k j a b false s).1.2
  rw [mem.2.2,turnedGrid]

theorem noPaidSeparator {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (k j : Fin 2) (ne : k ≠ j) (a b : Signs) :
    let y := finish false (landed k j a b true s)
    let z := finish false (landed k j a b false s)
    let path := fun e => (w.append (trip k j a b e)).append (recorder false)
    cls C y = cls C z ∧
    (∀ {d : Ctx} (u : Word Fr gTwo d),
      InClass C gTwo x ⟨d,(path true).append u⟩ ↔ InClass C gTwo x ⟨d,(path false).append u⟩) ∧
    (amplitude y = amplitude z ↔ b = origin) := by
  intro y z path
  have eq (d : Ctx) (u : Word Fr gTwo d) :
      (∃ v, Executes step u y v) ↔ ∃ v, Executes step u z v := by
    have orbit : y = ((z.1.1,APFOne.turnField^[clicks b] z.1.2),z.2) := finishOrbit k j a b s
    rw [orbit]
    exact runsIff z u _
  refine ⟨?_,?_,choiceMatters p h k j ne a b⟩
  · have same : InClass C gTwo y = InClass C gTwo z := by
      funext v
      exact propext (and_congr_left fun _ => eq _ v.2)
    exact Quot.sound same
  · intro d u
    have py : paid C hr x (path true) y := (oneRecorder p h k j ne a b true).1
    have pz : paid C hr x (path false) z := (oneRecorder p h k j ne a b false).1
    rw [py.2.2.2.2.2 u,pz.2.2.2.2.2 u,eq d u]

theorem cannotCertify {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (a b : Signs) (hb : b ≠ origin) :
    ¬ ∃ P : Set (WordFrom Fr gTwo) → Prop, ∀ e : Bool,
      let y := finish false (landed 0 1 a b e s)
      P (InClass C gTwo y) ↔ amplitude y = 2 * reading y := by
  rintro ⟨P,cert⟩
  have same : InClass C gTwo (finish false (landed 0 1 a b true s)) =
      InClass C gTwo (finish false (landed 0 1 a b false s)) := by
    funext u
    rw [finishOrbit 0 1 a b s]
    exact propext (and_congr_left fun _ =>
      runsIff (finish false (landed 0 1 a b false s)) u.2 (clicks b))
  have y := (cert true).mpr (matched p h 0 1 (by decide) a b)
  rw [same] at y
  exact hb ((bypass p h 0 1 (by decide) a b).2.2.2.mp ((cert false).mp y))

end Seeker.Dual238
