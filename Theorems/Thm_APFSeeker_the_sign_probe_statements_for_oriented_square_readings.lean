/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_sign_probe_statements_for_oriented_square_readings
title: Sign probe in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, SignProbe143.lean and its original source and build records.
statement: The actual pickup loads precisely this full field when the adjacent face is unturned.
-/
import Definitions.Def_APFSeeker_TheSignProbeForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.SignProbe143

open APFOne APFOne.Quarter APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

open APFOne.TicksBeforePair (site)

open Seeker.Native142 (slice next sliceTick)

open Seeker.Trial142 (reached served carried clock physicalField)

open Seeker.TrialField140 (liftRoom)

open Seeker.PlanarTrial142 (pick inlet)

/-- The actual pickup loads precisely this full field when the adjacent face is unturned. -/
theorem pickupFieldFor (A : PlanarTrial142.Flux) (off : A 0 1 = 0) (k : Fin 2) :
    (actQO pick (inlet (liftRoom (Patterns139.links A) (served k)))).1.1.2 = slice seed := by
  change madeFirstF Pickup142.point false (reached 6 _).1.1.2 = _
  rw [physicalField, Pickup142.prepared]
  congr 1
  funext p
  simp only [Pickup142.ready, seed, Pickup142.lower]
  rw [off,APFSib.Links.iPow_zero]

private theorem fromSeed (L : LinksQ) (x : StQ gTwo) (field : x.1.1.2 = slice seed)
    (link : x.1.2.1 = L) (n : Nat) : (reached n x).1.1.2 = slice (value L n) := by
  induction n with
  | zero => exact field
  | succ n ih =>
    change APFSib.Links.tickFirstThrough (clock n+1) ((reached n x).1.2.1 (clock n+1))
      (reached n x).1.1.2 = _
    rw [(carried n x).2.2,link,ih]
    exact sliceTick _ _ _

private theorem pickLink (u : StQ gTwo) : (actQO pick u).1.2.1 = u.1.2.1 := rfl

private theorem inletLink (u : StQ gTwo) : (inlet u).1.2.1 = u.1.2.1 :=
  congrArg Prod.fst (carried 6 u).2.2

private theorem liftLink (L : LinksQ) (s : St gTwo) : (liftRoom L s).1.2.1 = L := rfl

theorem flightFieldFor (A : PlanarTrial142.Flux) (off : A 0 1 = 0) (k : Fin 2) (n : Nat) :
    (reached n (actQO pick (inlet (liftRoom (Patterns139.links A) (served k))))).1.1.2 =
      slice (value (Patterns139.links A) n) := by
  apply fromSeed _ _ (pickupFieldFor A off k)
  rw [pickLink,inletLink,liftLink]

theorem pickupField (neg : Bool) (k : Fin 2) :
    (actQO pick (inlet (liftRoom (Square143.links neg) (served k)))).1.1.2 = slice seed :=
  pickupFieldFor (Square143.pattern neg) (by cases neg <;> decide) k

theorem flightField (neg : Bool) (k : Fin 2) (n : Nat) :
    (reached n (actQO pick (inlet (liftRoom (Square143.links neg) (served k))))).1.1.2 =
      slice (value (Square143.links neg) n) :=
  flightFieldFor (Square143.pattern neg) (by cases neg <;> decide) k n

theorem plus : value (Square143.links false) 8 detector = (⟨0,-8,8,0⟩,Pickup142.zeroN) := by
  decide +kernel

theorem minus : value (Square143.links true) 8 detector = zeroJ := by decide +kernel

theorem guard (neg : Bool) (k : Fin 2) :
    openFirstAt detector true
      (reached 8 (actQO pick (inlet (liftRoom (Square143.links neg) (served k))))).1.1.2 ↔ neg = false := by
  rw [flightField]
  cases neg
  · apply iff_of_true _ rfl
    exact ⟨site,by change (slice _ detector site).1 ≠ _; simp [slice,plus]⟩
  · apply iff_of_false _ Bool.noConfusion
    rintro ⟨q,h⟩
    change (slice _ detector q).1 ≠ _ at h
    by_cases e : q = site <;> simp [slice,e,minus,zeroJ] at h

end Seeker.SignProbe143
