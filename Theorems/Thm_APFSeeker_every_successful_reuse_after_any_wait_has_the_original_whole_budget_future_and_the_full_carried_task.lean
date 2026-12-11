/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_every_successful_reuse_after_any_wait_has_the_original_whole_budget_future_and_the_full_carried_task
title: Every successful reuse has the same paid future as the first service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3 and 115, original APFOne task and service.
status: Original supplied world, two instrumented flight depths, original three-key histories.
statement: For arbitrary initial memory, either outward depth, all three histories and any delay, a successful reuse of the unchanged serving process meets the whole family. All further continuations have precisely the original admission answers including the spent keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_next_original_service_runs_exactly_at_nonzero_home_gain_and_its_whole_future_has_the_original_price

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

open Seeker.Offer115
open Seeker.Lineage092 (served92)
open Seeker.Orbit101 (laps101)

namespace Seeker.Reuse116

open Seeker.FlightSymbol (gain)

theorem afterKeeper (C : NNReal) {x y : Room} (run : Executes step sameWord.val.2 x y)
    (v : ℤ × ℤ) (live : v ≠ (0,0)) :
    InClass C gTwo (ServingMotion.finish (state v y)) = InClass C gTwo y := by
  refine Eq.trans ?_ (CornerScalar.profile C v live y)
  apply ReturnTest.agree_gives_same_profile
  refine ⟨rfl,?_,?_⟩
  · intro i
    obtain ⟨_,_,w,_,kept⟩ := (executes_append step Seeker.Coupling.motion (writeServe site) x y).1 run
    obtain ⟨_,eq⟩ := (ServingMotion.executes_iff site w y).1 kept
    rw [eq]
    change Fin 2 at i
    fin_cases i <;> rfl
  · intro j
    fin_cases j <;> rfl

/-- Equality here includes every typed suffix together with the actual cost of the prefix.
It does not identify the literal fields or imply equality before the new service. -/
theorem afterService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (r : Route) (k : ℕ)
    (ok : InClass C gTwo x ⟨gTwo,complete b r k⟩) :
    remaining C x (complete b r k) = remaining C x Seeker.Coupling.trial := by
  have h := (whenService C hc hr run ad met b r k).1 ok
  have hy : y ∈ served92 C hr x := ⟨x,rfl,ad,run,met⟩
  have ref := referenceRun C hr hy (depth b r) k h
  funext u
  apply propext
  refine (transport C hc hr run b r k u.2).trans ?_
  change remaining C (room101 (depth b r) y) (reuse k) u ↔ _
  have paid : charge Seeker.Coupling.trial = keys := Seeker.Coupling.cost.2.1
  rw [chargedProfile C _ ref (reusePrice k),afterKeeper C run _ h,
    chargedProfile C Seeker.Coupling.trial run paid]

/-- The actual service, separate from the reference calculation. It begins in the
room obtained after the delay, reaches its own finish and serves the entire family. -/
theorem actualReuse (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (r : Route) (k : ℕ)
    (ok : InClass C gTwo x ⟨gTwo,complete b r k⟩) :
    let s := finish b r y
    let t := room101 k s
    let w := complete b r k
    Executes step (prefixWord b r) x s ∧ satisfies C hr s ∧
    Executes step (laps101 k) s t ∧ Executes step sameWord.val.2 t (ServingMotion.finish
      (act (writer site) (room101 2 t))) ∧ InClass C gTwo t sameWord.val ∧
    remaining C x w = remaining C x Seeker.Coupling.trial ∧
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    ∃ z, Executes step w x z ∧ Executes step sameWord.val.2 t z ∧ satisfies C hr z ∧
    ∀ {j : APFOne.Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro s t w
  obtain ⟨go,_,task,_,_,_⟩ := routeFacts C hc hr run b r
  obtain ⟨_,paid,bill⟩ := totalPrice C hc hr run b r k
  obtain ⟨z,allRun⟩ := ok.1
  obtain ⟨q,past,next⟩ := (executes_append step _ _ _ _).1 allRun
  have eq := (Seeker.Pair083.reached83 _ past).symm.trans (Seeker.Pair083.reached83 _ go)
  subst q
  obtain ⟨v,waited,again⟩ := (executes_append step _ _ _ _).1 next
  have et : v = t := (Seeker.Pair083.reached83 _ waited).symm.trans
    (Seeker.Pair083.reached83 _ (Seeker.Orbit101.lapRun101 k s))
  subst v
  have matchEnd : z = ServingMotion.finish (act (writer site) (room101 2 t)) := by
    obtain ⟨l,motion,written,⟨_,eqw⟩,kept⟩ :=
      (executes_append step Seeker.Coupling.motion (writeServe site) t z).1 again
    have eqL : l = room101 2 t := (Seeker.Lineage091.sixRuns91 _ _).1.1 motion
    rw [(ServingMotion.executes_iff site written z).1 kept |>.2,eqw,eqL]
  refine ⟨go,task,waited,matchEnd ▸ again,⟨⟨z,again⟩,ad.2⟩,
    afterService C hc hr run ad met b r k ok,paid,bill,z,allRun,again,
    Seeker.Home100.taskOnFlight C hr again 0,fun u => Seeker.Ring109.suffixAfterThreeKeys C w allRun paid u⟩

end Seeker.Reuse116
