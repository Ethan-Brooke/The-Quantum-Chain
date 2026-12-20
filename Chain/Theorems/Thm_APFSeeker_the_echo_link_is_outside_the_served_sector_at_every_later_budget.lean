/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_echo_link_is_outside_the_served_sector_at_every_later_budget
title: The specific echo link gives identical admission for every typed future after either original held knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The specific echo link gives identical admission for every typed future after either original held knock. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_an_unvisited_link_does_not_change_any_paid_future_of_the_served_receiver

set_option autoImplicit false

namespace Seeker.Link226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)

theorem initial (L : LinksQ) (k : Fin 2) : safe (liftRoom L (served k)) := by
  intro p q h
  change (served k).1.2 p q = zeroJ
  rw [served,Native142.seedAtFinish]
  have ne : p ≠ site := by intro u; subst p; exact h rfl
  simp [Native142.slice,Native142.seed,ne]

private theorem replaceTable {L R : LinksQ} (y : St gTwo)
    (h : safe (liftRoom L y)) (e : agrees L R) {t : Ctx} (w : Word Fr gTwo t) :
    (∃ z, Executes stepQO w (liftRoom L y) z) ↔ ∃ z, Executes stepQO w (liftRoom R y) z := by
  have l : (liftRoom L y).1.2.1 = L := rfl
  have a := commonFuture w (liftRoom L y) R h (l.symm ▸ e : agrees (liftRoom L y).1.2.1 R)
  have r : setFirst R (liftRoom L y) = liftRoom R y := rfl
  rw [r] at a
  exact a.symm

theorem allPaid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    {L R : LinksQ} (e : agrees L R) {t : Ctx} (w : Word Fr gTwo t) :
    let x := start site b named83
    let u := (Knock132.wholeWord k).append w
    InClassQO C gTwo (liftRoom L x) ⟨t,u⟩ ↔ InClassQO C gTwo (liftRoom R x) ⟨t,u⟩ := by
  intro x u
  have p := (TrialField140.named C hc hr b k).2
  have a := replaceTable (served k) (initial L k) e w
  unfold served at a
  exact ((p L).2.2 w).trans ((and_congr a Iff.rfl).trans ((p R).2.2 w).symm)

theorem originalEcho (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    {t : Ctx} (w : Word Fr gTwo t) :
    let x := start site b named83
    let u := (Knock132.wholeWord k).append w
    InClassQO C gTwo (liftRoom tubeFormLinks x) ⟨t,u⟩ ↔
      InClassQO C gTwo (liftRoom (nudgedTube 0 echo) x) ⟨t,u⟩ :=
  allPaid C hc hr b k echoAgrees w

end Seeker.Link226
