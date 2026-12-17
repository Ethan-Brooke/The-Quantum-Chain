/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_one_fixed_preparation_gives_a_common_physical_history_before_the_original_service_on_both_real_inlets
title: The two earlier inputs use one chosen native history with one fixed pair of reading times and the entire service price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The two earlier inputs use one chosen native history with one fixed pair of reading times and the entire service price. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_existing_two_real_sources_hit_the_physical_product_and_pay_the_full_original_bill
import Theorems.Thm_APFSeeker_the_actual_old_field_and_the_common_diagonal_product_have_identical_continuations
import Theorems.Thm_APFSeeker_the_fixed_window_runs_on_the_original_two_mark_addresses_before_a_single_writer

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

/-- This is a correspondence of all original continuation readings at the actual
cut. It is stronger than the single writer test. The field comparison is not an
extra physical operation. The actual prefix intentionally redraws place one. -/
theorem fixedHistory (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Bool) (m : Memory) :
    let p := factors i i
    let s := source m p
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    (∀ w t, ¬ hit w s t) ∧
    ∃ u z : Room,
      let q := pairOf (native u.2) (native z.2)
      Executes step buildUp s u ∧ stable u ∧ u.1 = s.1 ∧
      (∀ j, context89 u.2 j = context89 (Return.settled s).2 0) ∧
      Executes step twiceHere u z ∧ stable z ∧ z.1 = s.1 ∧
      q = pairRead (view u).1 (view u).1 ∧
      (∀ D', Return.cls D' z = Return.cls D' ((z.1.1,inlet q),z.2)) ∧
      Executes step (reset.append (FieldLap130.lap false)) z (launch p) ∧
      reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,serve⟩ ∧
      history C hr s serve (ready (launch p)) keys 3 := by
  intro p s
  obtain ⟨mem,proto,word,no,_⟩ := oldHistory C hc hr i m
  obtain ⟨lim,u,z,a,b,c,d,e,f,g,h⟩ := sharing s
  have run : Executes step common s z := (executes_append step _ _ _ _).mpr ⟨u,a,e⟩
  have book : ∀ j, z.1.1 j = false := by rw [g]; exact fun _ => rfl
  have grid : z.1.2 = inlet p := congrArg Prod.snd g
  exact ⟨mem,proto,word,no,u,z,a,b,c,d,e,f,g,h,commonClass i m z _ _ g h,
    closeNow C hc hr p ⟨(oldControl i).1,(oldControl i).2.1⟩ common run lim book grid⟩

theorem earlierSource (i : Bool) : source named83 (factors i i) = earlier i i := rfl

end Seeker.Past245
