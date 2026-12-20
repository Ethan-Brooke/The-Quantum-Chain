/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_the_original_serving_member_and_carrier_survive_recombining_two_successful_rooms
title: The original six ticks, writer carrier, keeper and full task at a mixed launch
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: The original six ticks, writer carrier, keeper and full task at a mixed launch. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_parts_of_one_native_run_can_be_rejoined_with_all_positive_guards

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem certify (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room)
    (r : Executes step Coupling.trial x (ready x))
    (t : satisfies C hr (ready x))
    (w : step gTwo gTwo (TurnWriter.writer site) (Match128.six x) (written x))
    (k : cls C (written x) = (alignTwo C hr site).carrier) :
    reaches C hr x := by
  have c := Coupling.cost.2.1
  have p := Relative225.price C _ _ _ r keys c 3 Fork240.basic
  exact ⟨p.2.1.mpr (Fork240.capacity C hc),⟨r,t,c,p⟩,w,k⟩

theorem mixSix (x y : Room) :
    Match128.six (mix x y) = mix (Match128.six x) (Match128.six y) :=
  (Pair083.reached83 _ (Run128.sixRun (mix x y))).symm.trans
    (Pair083.reached83 _ (Gate258.mixWord Coupling.motion (Run128.sixRun x) (Run128.sixRun y)))

theorem mixLaunch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (a : reaches C hr x) (b : reaches C hr y) : reaches C hr (mix x y) := by
  have e : cls C (written x) = cls C (written y) := a.2.2.2.trans b.2.2.2.symm
  have w := Gate258.mixStep (TurnWriter.writer site) a.2.2.1 b.2.2.1
  rw [← mixSix] at w
  have t : written (mix x y) = mix (written x) (written y) := w.2.symm
  have k : ready (mix x y) = mix (ready x) (ready y) := congrArg ServingMotion.finish t
  apply certify C hc hr
  · rw [k]
    exact Gate258.mixWord Coupling.trial a.2.1.1 b.2.1.1
  · rw [k]
    exact mixTask C hr _ _ a.2.1.2.1 b.2.1.2.1
  · rw [t]
    exact w
  · rw [t]
    exact (mixClass C _ _ e).trans a.2.2.2

theorem withTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x a : Room} (w : W) (p : Executes step w x a) (k : charge w ⊆ keys)
    (r : reaches C hr a) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x ⟨gTwo,w.append Coupling.trial⟩ ∧
    history C hr x (w.append Coupling.trial) (ready a) keys 3 := by
  have orig := Arrival255.original C hc hr x.2 true
  have e : Executes step (w.append Coupling.trial) x (ready a) :=
    (executes_append step _ _ _ _).mpr ⟨a,p,r.2.1.1⟩
  have cost : charge (w.append Coupling.trial) = keys := by
    rw [charge_append,r.2.1.2.2.1]
    exact Finset.union_eq_right.mpr k
  have paid := Relative225.price C _ _ _ e keys cost 3 Fork240.basic
  exact ⟨orig.1,orig.2.1,orig.2.2.1,paid.2.1.mpr (Fork240.capacity C hc),e,r.2.1.2.1,cost,paid⟩

end Seeker.Cross261
