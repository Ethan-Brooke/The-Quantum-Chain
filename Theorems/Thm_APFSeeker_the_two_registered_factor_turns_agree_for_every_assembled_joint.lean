/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_the_two_registered_factor_turns_agree_for_every_assembled_joint
title: Either registered home acts on every assembled joint by the same quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: Either registered home acts on every assembled joint by the same quarter turn. The assembly is mathematical.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourJointSheetsAndTheMarksOnlyControl

set_option autoImplicit false

namespace Seeker.Sheets224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)


open Seeker.First224
open Seeker.Homes223 (retag restore spectator)

theorem factor (u v : V3 → Bool → GaussianInt) (p q : V3) :
    Homes223.toJ (assemble (fun x y a b => pairM (u x a) (v y b)) p q) =
      APFTwoG.TwoWays.pairOf (Homes223.toN (pack (u p true) (u p false)))
        (Homes223.toN (pack (v q true) (v q false))) := by
  apply Prod.ext <;> apply APFTwoG.NumG.ext <;>
    simp [Homes223.toJ,Homes223.toN,assemble,productReading,pairM,pack,
      APFTwoG.TwoWays.pairOf,APFTwoG.TwoWays.cmul]

theorem turns (f : Sheets) :
    assemble (liftKnock knockFirst f) = turnField (assemble f) ∧
    assemble (liftKnock knockSecond f) = turnField (assemble f) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [assemble,liftKnock,knockFirst,knockSecond,productReading,pack,turnField,
      turnJ,turnInPlace,uTurn,qmul] <;> ring

theorem sameRoom (s : Room) (f : Sheets) :
    load s (liftKnock knockFirst f) = load s (liftKnock knockSecond f) := by
  rw [load,load,(turns f).1,(turns f).2]

theorem registeredBoth (s : Room) (f : Sheets) (tag : Bool)
    (live : ∀ a, s.1.1 (key a) = true) :
    let z := turned tag (load s f)
    (∀ a, Executes step (kick a tag) (load s f) z) ∧
    z.1.2 = assemble (liftKnock knockFirst f) ∧
    z.1.2 = assemble (liftKnock knockSecond f) ∧
    ∀ p q, let A : APFTwoG.NumG := ⟨0,1,0,0⟩
           let B : APFTwoG.NumG := ⟨0,0,0,1⟩
           let j := Homes223.toJ (assemble f p q)
           Homes223.toJ (z.1.2 p q) = APFTwoG.TwoWays.actFirst A B j ∧
           Homes223.toJ (z.1.2 p q) = APFTwoG.TwoWays.actSecond A B j := by
  intro z
  exact ⟨fun a => Homes223.kickRuns a tag _ (live a),(turns f).1.symm,
    (turns f).2.symm,Homes223.operations tag (load s f)⟩

/-- Reachability is an explicit condition. Both addresses have already been paid. -/
theorem registeredSuffix (C : NNReal) (x s : Room) (f : Sheets) (tag : Bool)
    (w : Word Fr gTwo gTwo) (run : Executes step w x (load s f))
    (cost : charge w = spent) (live : ∀ a, s.1.1 (key a) = true)
    (a : Bool) {t : Ctx} (u : Word Fr gTwo t) :
    InClass C gTwo x ⟨t,(w.append (kick a tag)).append u⟩ ↔
      (∃ y, Executes step u (turned tag (load s f)) y) ∧
        calibration gTwo (spent ∪ charge u) ≤ cap C gTwo := by
  have e : Executes step (w.append (kick a tag)) x (turned tag (load s f)) :=
    (executes_append step _ _ _ _).mpr ⟨_,run,(registeredBoth s f tag live).1 a⟩
  rw [Close124.fitsAfter C _ e,charge_append,cost,
    Finset.union_eq_left.mpr (Homes223.covered a tag)]

end Seeker.Sheets224
