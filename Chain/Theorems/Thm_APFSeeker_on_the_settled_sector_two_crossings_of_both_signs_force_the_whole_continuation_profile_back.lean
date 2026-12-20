/-
APF Foundation Ledger — private research, Seeker 303
name: APFSeeker_on_the_settled_sector_two_crossings_of_both_signs_force_the_whole_continuation_profile_back
title: Two crossings force the return on the settled sector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, master 9b4beede and Seeker 302.
statement: The signs distinguish settled first-ring states. For any two transitions crossing both signs with the displayed frame data restored, the first turn is fixed and the second recovers the whole profile.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_third_and_fourth_updates_can_agree_after_one_turn_with_no_possible_common_undo

set_option autoImplicit false

namespace Seeker.Reentry303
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

variable {C : NNReal} {n : Fin 4}

theorem heldExt (a b : Reading) (ha : held a) (hb : held b)
    (g : b.2 3 = a.2 3) (h : b.2 7 = a.2 7) : b = a := by
  obtain ⟨p,rfl⟩ := (heldPhase _).mp ha
  obtain ⟨q,rfl⟩ := (heldPhase _).mp hb
  have same : ∀ i j : Fin 4,
      eight j 3 = eight i 3 → eight j 7 = eight i 7 → j = i := by decide +kernel
  rw [same p q g h]

theorem forcedHalf (x y : Room) (hx : held (context89 x.2 0)) (hy : held (context89 y.2 0))
    (cross : ∀ j, signsAt j y = !signsAt j x) :
    context89 y.2 0 = image false (context89 x.2 0) := by
  have e := (effects true x).2.2.2.2
  have both : context89 (advance true x).2 0 = image false (context89 x.2 0) := by
    obtain ⟨i,p⟩ := (heldPhase _).mp hx
    rw [e,p,half,half]
  rw [← both]
  apply heldExt _ _ (settledPair true x hx).1 hy
  · exact (cross false).trans (crosses false x).symm
  · exact (cross true).trans (crosses true x).symm

/-- A conditional observation theorem on three cuts. There is no inverse premise
and no assumption that the signs classify arbitrary raw states. -/
theorem twoVisits (C : NNReal) (x y z : Room)
    (hx : held (context89 x.2 0)) (hy : held (context89 y.2 0))
    (hz : held (context89 z.2 0))
    (one : ∀ j, signsAt j y = !signsAt j x)
    (two : ∀ j, signsAt j z = !signsAt j y)
    (grid : z.1 = x.1)
    (listed : ∀ i, value (z.2.1 i) = value (x.2.1 i))
    (other : context89 z.2 1 = context89 x.2 1) :
    context89 y.2 0 = image false (context89 x.2 0) ∧
    agrees z x ∧ InClass C gTwo z = InClass C gTwo x := by
  have back (j : Bool) : signsAt j z = signsAt j x := by rw [two,one,Bool.not_not]
  have h : agrees z x := by
    refine ⟨grid,listed,Profile186.cells _ _ ?_⟩
    intro i
    fin_cases i
    · exact heldExt _ _ hx hz (back false) (back true)
    · exact other
  exact ⟨forcedHalf x y hx hy one,h,agree_gives_same_profile C _ _ h⟩

end Seeker.Reentry303
