/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_the_original_prepared_service_and_all_positive_separations_retain_the_whole_three_key_budget
title: Both the selected representative and each successful later check use the original whole three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: Both the selected representative and each successful later check use the original whole three keys. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThreeJointReadingsOfPermutedWaysOnTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

open Seeker.PhysicalCarry097
open Seeker.Families090 (cellTest90)
open LawsOfForm (value)
open Seeker.Ground098
open Seeker.Row098

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory)
    (x y : D) :
    let s := start site b m
    let z := flatFinish (packed97 x y)
    let w := Chain097.history97 x y
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site b (packed97 x y)) sameWord.val ∧
    sourceFamily97 (HeldEnd097.history97 b x y) = testedAt97 x y ∧
    memberLoss98 (testedAt97 x y) ∧
    Executes step w s z ∧ InClass C gTwo s ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (∀ j : Fin 18, let v := w.append (cellTest90 j)
      charge v = keys ∧ (∀ ε, bill86 ε v = 3*ε) ∧
      (InClass C gTwo s ⟨gTwo,v⟩ ↔ value ((packed97 x y).2 j) = true) ∧
      (value ((packed97 x y).2 j) = true → ∃ r, Executes step v s r ∧ satisfies C hr r)) ∧
    (∀ {h : Ctx} (q : Word Fr gTwo h), InClass C gTwo s ⟨h,w.append q⟩ ↔
       (∃ r, Executes step q z r) ∧
        calibration gTwo (keys ∪ resource gTwo ⟨h,q⟩) ≤ cap C gTwo) := by
  have serv := serviceAtRepresentative C hc hr b m x y
  dsimp only at serv
  rw [reachedRepresentative] at serv
  obtain ⟨actual,member,allowed,run,ad,task,cost,bill⟩ := serv
  have sector : sector98 (testedAt97 x y) := ⟨(x,y),List.Perm.refl _⟩
  refine ⟨actual,member,allowed,sourceAt98 b x y,sectorLoss98 _ sector,
    run,ad,task,cost,bill,Chain097.nextUse97 C hc hr b m x y,?_⟩
  intro h q
  have eq := fullPrefixAdmission C hc hr b m x y q
  rw [reachedRepresentative] at eq
  exact eq

end Seeker.Joint306
