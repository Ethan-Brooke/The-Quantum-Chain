/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_every_table_on_the_eighteen_interior_readings_has_a_native_mark_expression
title: Implementing any finite table on the eighteen interior readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: Finite Boolean tests are built from the existing blank, crossing, variable and juxtaposition constructors. No table lookup is added to the execution language.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OriginalReceiverTablesAndPaidRestoration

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

theorem atPin (x : Room) (i : Fin 18) : readExpr x (pinBit i) = bits x i := by
  fin_cases i <;> rfl

theorem atBoth (x : Room) (a b : Expr) :
    readExpr x (both a b) = (readExpr x a && readExpr x b) := by
  change (!(!readExpr x a || !readExpr x b)) = _
  cases readExpr x a <;> cases readExpr x b <;> rfl

theorem atChoice (x : Room) (p a b : Expr) :
    readExpr x (selectBit p a b) = if readExpr x p then readExpr x a else readExpr x b := by
  change (readExpr x (both p a) || readExpr x (both (.cross p) b)) = _
  rw [atBoth,atBoth]
  change ((readExpr x p && readExpr x a) || ((!readExpr x p) && readExpr x b)) = _
  cases readExpr x p <;> simp

theorem atEnable (x : Room) : readExpr x enabled = true ↔ litAt x := by
  unfold enabled
  rw [atBoth,Bool.and_eq_true]
  exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2,fun h => ⟨h 0,h 1⟩⟩

theorem matchBits (v : Bits) (s : Finset (Fin 18)) :
    ∃ e : Expr, ∀ x, readExpr x e = true ↔ ∀ i ∈ s, bits x i = v i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.cross .blank,fun x => iff_of_true rfl ?_⟩
    simp
  | @insert i s _ ih =>
    obtain ⟨e,h⟩ := ih
    let test : Expr := if v i then pinBit i else .cross (pinBit i)
    have a (x : Room) : readExpr x test = true ↔ bits x i = v i := by
      unfold test
      cases v i
      · change (!readExpr x (pinBit i)) = true ↔ _
        rw [atPin]
        cases bits x i <;> decide
      · change readExpr x (pinBit i) = true ↔ _
        rw [atPin]
    refine ⟨both test e, fun x => ?_⟩
    rw [atBoth,Bool.and_eq_true,a,h,Finset.forall_mem_insert]

theorem matchList (s : Finset Bits) :
    ∃ e : Expr, ∀ x, readExpr x e = true ↔ bits x ∈ s := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.blank,fun x => ?_⟩
    change false = true ↔ _
    simp
  | @insert v s _ ih =>
    obtain ⟨e,h⟩ := ih
    obtain ⟨d,k⟩ := matchBits v Finset.univ
    refine ⟨.beside d e, fun x => ?_⟩
    change (readExpr x d || readExpr x e) = true ↔ _
    rw [Bool.or_eq_true,h,k,Finset.mem_insert]
    simp only [Finset.mem_univ,forall_const,funext_iff]

/-- Compile the Boolean rule once. No input to the resulting expression is
a label naming which history happened. -/
theorem represent (f : Bits → Bits) :
    ∃ e : Fin 18 → Expr, ∀ x i, readExpr x (e i) = f (bits x) i := by
  have bit (i : Fin 18) : ∃ e : Expr, ∀ x, readExpr x e = f (bits x) i := by
    obtain ⟨e,d⟩ := matchList (Finset.univ.filter (fun a => f a i = true))
    refine ⟨e,fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [d,Finset.mem_filter,Finset.mem_univ,true_and]
  choose e h using bit
  exact ⟨e,fun x i => h i x⟩

end Seeker.Return304
