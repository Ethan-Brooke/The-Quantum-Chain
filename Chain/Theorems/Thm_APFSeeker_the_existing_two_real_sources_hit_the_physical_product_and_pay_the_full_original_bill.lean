/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_existing_two_real_sources_hit_the_physical_product_and_pay_the_full_original_bill
title: Each historical diagonal packet matches the full physical profile along one common admitted service even though exact raw equality is impossible
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: Each historical diagonal packet matches the full physical profile along one common admitted service even though exact raw equality is impossible. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_history_occurs_exactly_on_the_field_sector_and_writer_success_does_not_force_it
import Theorems.Thm_APFSeeker_the_same_two_knock_product_can_feed_the_original_writer_immediately_at_the_matching_cut
import Theorems.Thm_APFSeeker_the_old_real_products_and_the_matching_native_field_have_the_same_continuations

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

theorem oldControl : ∀ i : Bool, opposed (factors i i) ∧ alive (factors i i) ∧
    light (factors i i) ∧ ¬ sized (factors i i) := by
  unfold opposed alive light Loader244.bothColumns SideOpen sized axisNorm
  decide +kernel

theorem oldHistory (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Bool) (m : Memory) :
    let p := factors i i
    let s := source m p
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    (∀ w t, ¬ hit w s t) ∧
    ∃ (a b : W) (u z t : Room),
      let q := pairOf (native u.2) (native z.2)
      let v := (a.append twiceHere).append closeWord
      walk = a.append (twiceHere.append b) ∧ Executes step a s u ∧ stable u ∧
      Executes step twiceHere u z ∧ stable z ∧ u.1 = z.1 ∧ z.1 = s.1 ∧
      (∀ D', Return.cls D' z = Return.cls D' ((z.1.1,inlet q),z.2)) ∧
      Executes step b z t ∧ Executes step closeWord t (ready (launch p)) ∧
      reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,whole⟩ ∧
      history C hr s whole (ready (launch p)) keys 3 ∧
      Executes step (reset.append (FieldLap130.lap false)) z (launch p) ∧
      InClass C gTwo s ⟨gTwo,v⟩ ∧ history C hr s v (ready (launch p)) keys 3 := by
  intro p s
  obtain ⟨mem,proto,word,_⟩ := named241 C hc hr true 0
  obtain ⟨o,l,j,nos⟩ := oldControl i
  have no : ∀ w t, ¬ hit w s t := fun w _ h => nos ((axes p).mp (anyHit w h p j rfl).1)
  obtain ⟨t,a,b,u,z,e,g,k,x,d,y,f,h,r,v,n,sign,q⟩ := rowWitness i m
  have nz : n ≠ (0,0) := by rcases sign with rfl|rfl <;> decide
  have grid : z.1.2 = inlet p := congrArg Prod.snd r
  have book : ∀ j, z.1.1 j = false := by rw [r]; exact fun _ => rfl
  have go := (executes_append step a twiceHere s z).mpr ⟨u,x,y⟩
  have cost := (walkRun s).1
  rw [k,← Word.append_assoc,charge_append] at cost
  have lim := Finset.Subset.trans Finset.subset_union_left cost
  obtain ⟨stepEnd,hitEnd,ad,price⟩ := completeService C hc hr m p o l e g
  obtain ⟨now,_,ad',price'⟩ := closeNow C hc hr p ⟨o,l⟩ _ go lim book grid
  exact ⟨mem,proto,word,no,a,b,u,z,t,k,x,d,y,f,h,r,atCut z p _ n grid q nz,v,
    stepEnd,hitEnd,ad,price,now,ad',price'⟩

end Seeker.Past245
