/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_blank_statements_for_signed_receiver_tests
title: Blank in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Blank161.lean and its original source and build records.
statement: Both offered sign entries are originally blank, including at the end of the already completed seven-address history.
-/
import Theorems.Thm_APFSeeker_the_ledger_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Blank161

open APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open Seeker.Word161 (key terminal)

open Seeker.Ledger161 (port)

open Seeker.TrialField140 (liftRoom)

open Seeker.Word160 (detectorKey pickupKey)

/-- Both offered sign entries are originally blank, including at the
end of the already completed seven-address history. -/
theorem prefixBlank (A : ℤ → ℤ → ZMod 4) (k : Fin 2) (offer : Bool) :
    let z := liftRoom (Patterns139.links A) (Trial142.served k)
    (Ledger160.finish .across z).1.1.1 (key 10 (port offer) false) = false := by
  intro z
  have h1 : key 10 (port offer) false ≠ detectorKey .across := by cases offer <;> decide
  have h2 : key 10 (port offer) false ≠ pickupKey .across := by cases offer <;> decide
  have h3 : key 10 (port offer) false ≠ Receiver148.detectorKey := by cases offer <;> decide
  have h4 : key 10 (port offer) false ≠ Receiver148.pickupKey := by cases offer <;> decide
  rw [Ledger160.book,Function.update_of_ne h1,Function.update_of_ne h2,
    Function.update_of_ne h3,Function.update_of_ne h4]
  cases offer <;> rfl

private theorem carried (x : StQ gTwo) (r : TiedGrid.Rc) :
    (Trial142.reached 10 x).1.1.1 r = x.1.1.1 r :=
  congrFun (Trial142.carried 10 x).1 r

theorem wasBlank (A : ℤ → ℤ → ZMod 4) (k : Fin 2) (offer : Bool) :
    let z := liftRoom (Patterns139.links A) (Trial142.served k)
    (Trial142.reached 10 (Ledger160.finish .across z)).1.1.1 (key 10 (port offer) false) = false := by
  intro z
  exact (carried (Ledger160.finish .across z) _).trans (prefixBlank A k offer)

private theorem stays (x : StQ gTwo) (offer : Bool) :
    (terminal 10 (port offer) false x).1.1.1 (key 10 (port (!offer)) false) =
      x.1.1.1 (key 10 (port (!offer)) false) := by
  have apart : key 10 (port (!offer)) false ≠ key 10 (port offer) false := by cases offer <;> decide
  rw [(Word161.data 10 (port offer) false x).1,Function.update_of_ne apart]

theorem otherBlank (A : ℤ → ℤ → ZMod 4) (k : Fin 2) (offer : Bool) :
    let z := liftRoom (Patterns139.links A) (Trial142.served k)
    (terminal 10 (port offer) false (Ledger160.finish .across z)).1.1.1
      (key 10 (port (!offer)) false) = false := by
  intro z
  exact (stays (Ledger160.finish .across z) offer).trans (prefixBlank A k (!offer))

end Seeker.Blank161
