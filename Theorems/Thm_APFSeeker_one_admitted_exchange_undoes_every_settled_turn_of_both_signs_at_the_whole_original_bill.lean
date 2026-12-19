/-
APF Foundation Ledger — private research, Seeker 303
name: APFSeeker_one_admitted_exchange_undoes_every_settled_turn_of_both_signs_at_the_whole_original_bill
title: One physical undo on the settled domain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, master 9b4beede and Seeker 302.
statement: At any two complete prefixes with both signs crossed and the displayed remainder preserved, the same exchange word recovers the earlier profile and every paid future. The discrimination criterion at the two held cuts of pass 302 is separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_reentry_of_the_signs_and_reversal_on_the_original_three_address_trial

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

/-- A single undo, independent of how the second completed cut was reached.
In particular the second prefix can be a continuation of the first. -/
theorem sectorUndo (hr : Respects C) (b : Bool) (p q : LocalWord) (x y : Room)
    (before : Complete C hr b p x) (later : Complete C hr b q y)
    (hx : held (context89 x.2 0)) (hy : held (context89 y.2 0))
    (cross : ∀ j, signsAt j y = !signsAt j x)
    (grid : y.1 = x.1) (listed : ∀ i, value (y.2.1 i) = value (x.2.1 i))
    (lit : ∀ i, value (y.2.1 i) = true)
    (other : context89 y.2 1 = context89 x.2 1) :
    let z := advance false y
    Executes step (once false) y z ∧ charge (once false) = ∅ ∧
    Complete C hr b (q.append (once false)) z ∧ agrees z x ∧
    InClass C gTwo z = InClass C gTwo x ∧
    ∀ {g : Ctx} (w : Word Fr gTwo g),
      InClass C gTwo (launch b) ⟨g,(q.append (once false)).append w⟩ ↔
      InClass C gTwo (launch b) ⟨g,p.append w⟩ := by
  intro z
  obtain ⟨run,G,L,R,E⟩ := effects false y
  have complete : Complete C hr b (q.append (once false)) z :=
    Time185.addRun C hr b _ _ _ _ later run (by rw [free]; exact Finset.empty_subset _)
      (Series150.keepsTask C hr _ _ G (by rw [L]; exact lit) later.2.2.1)
  have same : agrees z x := by
    refine ⟨G.trans grid,fun i => (congrArg value (congrFun L i)).trans (listed i),
      Profile186.cells _ _ ?_⟩
    intro i
    fin_cases i
    · change context89 (advance false y).2 0 = context89 x.2 0
      rw [E,forcedHalf x y hx hy cross]
      obtain ⟨j,e⟩ := (heldPhase _).mp hx
      rw [e,half,half,show j + 2 + 2 = j by fin_cases j <;> rfl]
    · exact R.trans other
  refine ⟨run,free false,complete,same,agree_gives_same_profile C _ _ same,?_⟩
  intro g w
  rw [complete.2.2.2.2.2 w,before.2.2.2.2.2 w]
  exact and_congr (Return297.moves w same).2 Iff.rfl

/-- The old empty-key eraser cannot cross even the first sign on both
settled starts. No claim that a chosen intervention is the own step. -/
theorem oldCannotCross (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (h : ready n) (k m : Nat) (hk : 2 ≤ k) :
    ¬ ∀ v, signsAt false (stateAt (stopped n v k m) recover) =
      !signsAt false (stopped n v k m) := by
  intro all
  have h0 := all false
  have e := (settledReturn hc hr b h k m hk false).2.2.2.2.1
  have f : context89 (stopped n false k m).2 0 = fieldAt 2 :=
    (capture hc hr b h false k m hk).2.2.2.2.1
  unfold signsAt at h0
  rw [e,f] at h0
  exact Bool.false_ne_true h0

end Seeker.Reentry303
