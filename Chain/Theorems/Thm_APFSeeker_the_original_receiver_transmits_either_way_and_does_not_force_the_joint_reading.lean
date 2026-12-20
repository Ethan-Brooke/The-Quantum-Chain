/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_the_original_receiver_transmits_either_way_and_does_not_force_the_joint_reading
title: One original B06 source supports both orders and the equal memory alternative at the same whole price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: One original B06 source supports both orders and the equal memory alternative at the same whole price.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_whole_traveling_field_depends_only_on_the_sum_of_the_two_command_counts_modulo_four
import Theorems.Thm_APFSeeker_preserving_even_the_ties_with_the_reference_in_both_orders_selects_the_product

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

theorem fullFieldIff {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s)
    (k j k' j' : Fin 2) (ne : k ≠ j) (ne' : k' ≠ j') (a b c d : Signs) :
    (landed k j a b true s).1.2 = (landed k' j' c d true s).1.2 ↔
      result false a b = result false c d := by
  refine ⟨?_,equalField _ _ _ _ _ _ _ _ _⟩
  intro fields
  have eq : amplitude (landed k j a b true s) = amplitude (landed k' j' c d true s) :=
    congrArg (fun F => amplitude ((s.1.1,F),s.2)) fields
  have prod (i r : Fin 2) (u : i ≠ r) (t v : Signs) :
      amplitude (landed i r t v true s) = 2 * result false t v := by
    have m := matched p h i r u t v
    have g := (oneRecorder p h i r u t v true).2.2.1
    exact m.trans (congrArg (fun x : GaussianInt => 2 * x) g)
  rw [prod k j ne,prod k' j' ne'] at eq
  exact mul_left_cancel₀ (show (2 : GaussianInt) ≠ 0 by decide) eq

/-- One preparation precedes every choice. Only the original service
is claimed as a member of the original joint protocol. -/
theorem named238 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (v : Bool) :
    let x := start site v named83
    let s := afterService89 named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut v named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    paid C hr x serveThenSettle89 s ∧
    ∃ (u : Word Fr gTwo gTwo) (t : Room),
      let w := serveThenSettle89.append u
      paid C hr x w t ∧ t.1 = s.1 ∧ initial t ∧
      ∀ (k j : Fin 2), k ≠ j → ∀ (a b : Signs) (e : Bool),
        let r := harbor j a t
        let y := landed k j a b e t
        let z := finish false y
        paid C hr x ((w.append (dial j true a)).append sail) r ∧
        amplitude r = 2 * localNumber origin * localNumber a ∧
        paid C hr x (w.append (trip k j a b e)) y ∧
        signAt y k = a ∧ signAt y j = b ∧
        paid C hr x ((w.append (trip k j a b e)).append (recorder false)) z ∧
        reading z = result false a b ∧ reading z = offeredNumber y j * offeredNumber y k ∧
        (amplitude z = 2 * reading z ↔ e = true ∨ b = origin) := by
  intro x s
  obtain ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,p⟩ := launch C hc hr v
  obtain ⟨u,t,q,g,h⟩ := prepare p (originalGain named83)
  refine ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,p,u,t,q,g,h,?_⟩
  intro k j ne a b e
  obtain ⟨f,_,_,d⟩ := firstLeg q h k j ne a
  obtain ⟨l,m,n,_⟩ := secondLeg q h k j ne a b e
  obtain ⟨c,_,r,o⟩ := oneRecorder q h k j ne a b e
  refine ⟨f,d,l,m,n,c,r,o,?_⟩
  cases e
  · simpa only [Bool.false_eq_true,false_or] using (bypass q h k j ne a b).2.2.2
  · exact iff_of_true (matched q h k j ne a b) (Or.inl rfl)

end Seeker.Dual238
