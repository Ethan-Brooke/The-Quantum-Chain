/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_a_single_permutation_fits_all_histories_exactly_when_their_identifications_agree
title: Repeated histories require agreement in both directions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: The attained interior values determine a permutation extension when the two partitions agree. Every pair of physical holds fitting the two lists must preserve and reflect profile equality.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OnePairOfHoldsForTwoFamiliesOfOriginalHistories

set_option autoImplicit false

namespace Seeker.Physical305
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

open Seeker.Return304
open APFPaper5.K2 (ExecutesAs)

variable {C : NNReal}


variable {I : Type}

/-- Pass to the attained values before extending the correspondence. -/
theorem extendTable (a b : I → Bits) (same : ∀ i j, a i = a j ↔ b i = b j) :
    ∃ f : Equiv.Perm Bits, ∀ i, f (a i) = b i := by
  classical
  let r : Set.range a → I := fun t => t.property.choose
  have hit (t : Set.range a) : a (r t) = t.val := t.property.choose_spec
  have inj : Function.Injective (fun t : Set.range a => b (r t)) := by
    intro s t eq
    exact Subtype.ext ((hit s).symm.trans (((same _ _).mpr eq).trans (hit t)))
  obtain ⟨f,h⟩ := Equiv.Perm.exists_extending_pair
    (fun t : Set.range a => t.val) (fun t => b (r t)) Subtype.val_injective inj
  refine ⟨f,fun i => ?_⟩
  let t : Set.range a := ⟨a i,i,rfl⟩
  exact (h t).trans ((same (r t) i).mp (hit t))

theorem consistent {x y : I → Room} (u : Wire twoModulators.dims)
    (none : charge (instruction u) = ∅)
    (fit : ∀ i, InClass C gTwo (push u (x i)) = InClass C gTwo (y i))
    (i j : I) (eq : InClass C gTwo (x i) = InClass C gTwo (x j)) :
    InClass C gTwo (y i) = InClass C gTwo (y j) :=
  (fit i).symm.trans ((sameObject.mp (descends none eq)).trans (fit j))

theorem pairOnlyIf {hr : Respects C} {b : Bool} {p q : I → LocalWord} {x y : I → Room}
    (a : pairFor hr b p q x y) (i j : I) :
    InClass C gTwo (x i) = InClass C gTwo (x j) ↔
    InClass C gTwo (y i) = InClass C gTwo (y j) := by
  obtain ⟨u,v,fee,cost,_,_,_,_,_,run⟩ := a
  exact ⟨consistent (x := x) (y := y) u fee (fun t => (run t).1.2.2.2.1) i j,
    consistent (x := y) (y := x) v cost (fun t => (run t).2.2.2.2.1) i j⟩

end Seeker.Physical305
