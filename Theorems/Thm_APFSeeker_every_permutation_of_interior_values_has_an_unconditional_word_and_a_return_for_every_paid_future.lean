/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_every_permutation_of_interior_values_has_an_unconditional_word_and_a_return_for_every_paid_future
title: Every permutation of the interior values has a physical inverse on readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: The two fixed native words undo one another on the full observable receiver in either order, on all rooms. Both keep no key. Literal two-sided reversal fails for the compiled words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_table_wire_is_free_on_the_whole_receiver_and_has_no_literal_two_sided_reverse

set_option autoImplicit false

namespace Seeker.Return304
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

variable {C : NNReal} {n : Fin 4}

theorem offSector (e : Fin 18 → Expr) (x : Room) (h : ¬ litAt x) :
    bits (push (guarded e) x) = bits x := by
  funext i
  rw [guardedRead,if_neg (fun a => h ((atEnable x).mp a))]

theorem undoValues (p : Equiv.Perm Bits) (e d : Fin 18 → Expr)
    (a : ∀ x i, readExpr x (e i) = p (bits x) i)
    (b : ∀ x i, readExpr x (d i) = p.symm (bits x) i) (x : Room) :
    agrees (push (guarded d) (push (guarded e) x)) x := by
  let y := push (guarded e) x
  obtain ⟨g,l⟩ := leftAlone e x
  obtain ⟨g',l'⟩ := leftAlone d y
  refine ⟨g'.trans g,fun i => congrArg value (congrFun (l'.trans l) i),?_⟩
  change ∀ i, bits (push (guarded d) y) i = bits x i
  have iff : litAt y ↔ litAt x := by
    unfold litAt
    rw [show y.2.1 = x.2.1 from l]
  by_cases h : litAt x
  · have eq : bits y = p (bits x) := (tableOn e x h).trans (funext (a x))
    intro i
    rw [guardedRead,if_pos ((atEnable y).mpr (iff.mpr h)),b,eq,Equiv.symm_apply_apply]
  · intro i
    rw [offSector d y (mt iff.mp h),show bits y = bits x from offSector e x h]

theorem permutation (C : NNReal) (p : Equiv.Perm Bits) :
    ∃ u v : Wire twoModulators.dims,
      charge (instruction u) = ∅ ∧ charge (instruction v) = ∅ ∧
      (∀ x, litAt x → bits (push u x) = p (bits x)) ∧
      (∀ x, (push u x).1 = x.1 ∧ (push u x).2.1 = x.2.1) ∧
      (∀ x, InClass C gTwo x ⟨gTwo,instruction u⟩ ∧
        InClass C gTwo x ⟨gTwo,instruction v⟩ ∧
        agrees (push v (push u x)) x ∧ agrees (push u (push v x)) x) ∧
      (∀ w : LocalWord, ¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
        (fun g a j => j ∈ resource g a) step (instruction u) w) := by
  obtain ⟨e,a⟩ := represent p
  obtain ⟨d,b⟩ := represent p.symm
  exact ⟨guarded e,guarded d,emptyKeys e,emptyKeys d,
    fun x h => (tableOn e x h).trans (funext (a x)),leftAlone e,
    fun x => ⟨admitted C _ (emptyKeys e) x,admitted C _ (emptyKeys d) x,
      undoValues p e d a b x,undoValues p.symm d e b a x⟩,noRaw C e⟩

/-- Equality after the constructed undo includes every subsequent typed
test with the original prefix, including tests that cannot execute. -/
theorem restoreAt {hr : Respects C} {b : Bool} {p q : LocalWord} {x z : Room}
    (a : Complete C hr b p x) (d : Complete C hr b q z) (e : agrees z x) :
    restored C hr b p q x z := by
  refine ⟨d,e,agree_gives_same_profile C _ _ e,?_⟩
  intro g w
  rw [d.2.2.2.2.2 w,a.2.2.2.2.2 w]
  exact and_congr (Return297.moves w e).2 Iff.rfl

theorem paidWire {hr : Respects C} {b : Bool} {p : LocalWord} {x : Room}
    (d : Complete C hr b p x) (h : litAt x) {u : Wire twoModulators.dims}
    (fee : charge (instruction u) = ∅)
    (frame : (push u x).1 = x.1 ∧ (push u x).2.1 = x.2.1) :
    Complete C hr b (p.append (instruction u)) (push u x) :=
  Time185.addRun C hr b _ _ _ _ d (runOne u x) (by rw [fee]; exact Finset.empty_subset _)
    (Series150.keepsTask C hr _ _ frame.1 (by rw [frame.2]; exact h) d.2.2.1)

end Seeker.Return304
