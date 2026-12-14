/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_late_ledger_statements_for_signed_receiver_tests
title: Late ledger in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, LateLedger161.lean and its original source and build records.
statement: Establishes late ledger results for signed receiver tests, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheLateLedgerForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.LateLedger161

open APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.TicksBeforePair (site)

open Seeker.Word161 (key addr terminal)

open Seeker.TrialField140 (liftRoom)

open Seeker.Word160 (detectorKey pickupKey)

theorem fresh (flipped : Bool) : addr 11 (port flipped) false ∉ Ledger160.seven .across := by
  unfold Ledger160.seven Ledger160.six Receiver148.paid
  rw [show Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  cases flipped <;> simp [addr,key,port,Ledger160.detectorAddr,Ledger160.pickupAddr,Word160.detectorKey,
    Word160.pickupKey,Word160.detector,Word160.pickup,Receiver148.pickupAddr,Receiver148.detectorAddr,
    Receiver148.pickupKey,Receiver148.detectorKey,Receiver148.pickup,Receiver148.detector,
    TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt,inlE,inrE]

theorem price (flipped : Bool) : calibration gTwo (Ledger161.paid 11 (port flipped) false) = 8 :=
  Ledger161.price 11 (port flipped) false (fresh flipped)

theorem prefixBlank (A : ℤ → ℤ → ZMod 4) (k : Fin 2) (offer : Bool) :
    let z := liftRoom (Patterns139.links A) (Trial142.served k)
    (Ledger160.finish .across z).1.1.1 (key 11 (port offer) false) = false := by
  intro z
  have h1 : key 11 (port offer) false ≠ detectorKey .across := by cases offer <;> decide
  have h2 : key 11 (port offer) false ≠ pickupKey .across := by cases offer <;> decide
  have h3 : key 11 (port offer) false ≠ Receiver148.detectorKey := by cases offer <;> decide
  have h4 : key 11 (port offer) false ≠ Receiver148.pickupKey := by cases offer <;> decide
  rw [Ledger160.book,Function.update_of_ne h1,Function.update_of_ne h2,
    Function.update_of_ne h3,Function.update_of_ne h4]
  cases offer <;> rfl

private theorem carried (x : StQ gTwo) (r : TiedGrid.Rc) :
    (Trial142.reached 11 x).1.1.1 r = x.1.1.1 r :=
  congrFun (Trial142.carried 11 x).1 r

theorem wasBlank (A : ℤ → ℤ → ZMod 4) (k : Fin 2) (offer : Bool) :
    let z := liftRoom (Patterns139.links A) (Trial142.served k)
    (Trial142.reached 11 (Ledger160.finish .across z)).1.1.1 (key 11 (port offer) false) = false := by
  intro z
  exact (carried (Ledger160.finish .across z) _).trans (prefixBlank A k offer)

private theorem stays (x : StQ gTwo) (offer : Bool) :
    (terminal 11 (port offer) false x).1.1.1 (key 11 (port (!offer)) false) =
      x.1.1.1 (key 11 (port (!offer)) false) := by
  have apart : key 11 (port (!offer)) false ≠ key 11 (port offer) false := by cases offer <;> decide
  rw [(Word161.data 11 (port offer) false x).1,Function.update_of_ne apart]

theorem otherBlank (A : ℤ → ℤ → ZMod 4) (k : Fin 2) (offer : Bool) :
    let z := liftRoom (Patterns139.links A) (Trial142.served k)
    (terminal 11 (port offer) false (Ledger160.finish .across z)).1.1.1
      (key 11 (port (!offer)) false) = false := by
  intro z
  exact (stays (Ledger160.finish .across z) offer).trans (prefixBlank A k (!offer))

end Seeker.LateLedger161
