/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_ThreeJointReadingsOfPermutedWaysOnTheOriginalReceiver
title: The candidate acts on all eight ways before the existing joint reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: The candidate acts on all eight ways before the existing joint reading. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_step_preserves_the_number_on_all_tallies_exactly_when_its_observations_descend
import Theorems.Thm_APFSeeker_the_097_certificate_at_the_physical_representative_with_the_original_alignment_service_and_whole_three_key_bill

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

abbrev W := WayN 2
abbrev Move := Equiv.Perm W
abbrev Chart := Quotient (UpToUnit 2)

def east : D := (false,false)
def north : D := (true,false)
def west : D := (true,true)
def south : D := (false,true)

/-- One elementary contribution. No association between input and output rings is imposed. -/
def atom (w : W) : Vec 2 := fun i => if w.1 = i then signs94 w.2 else 0

/-- Pushing counts forward uses the inverse permutation on indices. -/
def push (p : Move) (t : W → ℤ) : W → ℤ := fun w => t (p.symm w)

def tally (x y : D) := tallyN (testedAt97 x y)
def image (p : Move) (x y : D) := numN (push p (tally x y))
def joint (p : Move) (x y : D) : Chart := JtSum [image p x y]

def probe (p : Move) (y : D) := joint p north y

def three (p : Move) : Prop :=
  probe p east = probe p north ∧ probe p north = probe p west

def twins (p : Move) : Prop := ∀ w, p (oppN w) = oppN (p w)

def stays (p : Move) : Prop := ∀ i : Fin 2, ∀ d e : D, (p (i,d)).1 = (p (i,e)).1

def testAt (C : NNReal) (b : Bool) (m : Memory) (x y : D) (w : WordFrom Fr gTwo) : Prop :=
  InClass C gTwo (start site b m) ⟨w.1,(Chain097.history97 x y).append w.2⟩

/-- The proposed readout is operationally separable at a fixed, priced boundary.
Each test has the same word on all preparations. No correctness of a step on
arbitrary input tallies, and no free acquisition, belongs to this condition. -/
def observable (C : NNReal) (b : Bool) (m : Memory) (p : Move) : Prop :=
  ∀ x y x' y' : D, joint p x y ≠ joint p x' y' →
    ∃ w, ¬ (testAt C b m x y w ↔ testAt C b m x' y' w)

def flip : Move :=
  ⟨Fiber220.swap,Fiber220.swap,Fiber220.swappable,Fiber220.swappable⟩

end Seeker.Joint306
