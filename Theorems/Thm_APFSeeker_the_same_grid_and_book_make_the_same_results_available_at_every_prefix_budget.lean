/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_the_same_grid_and_book_make_the_same_results_available_at_every_prefix_budget
title: All attainable grid and book results at a fixed prefix bill are independent of the starting marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: All attainable grid and book results at a fixed prefix bill are independent of the starting marks. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_omitting_the_pure_mark_tests_preserves_every_successful_endpoint_and_the_exact_ledger

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

theorem available (k : Ctx) (C : NNReal) (K : Finset (Rec gTwo))
    (P : APFPaper6.TiedGrid.St → Finset (Rec gTwo) → Prop)
    {x y : Room} (eq : x.1 = y.1) :
    attainable k C K x P → attainable k C K y P := by
  rintro ⟨w,z,e,c,t⟩
  obtain ⟨v,f,g⟩ := replay w (y := y) e eq
  refine ⟨loose w,v,f,?_,?_⟩
  · rw [sameCharge]
    exact c
  · rw [sameCharge,← g]
    exact t

theorem gridResults (k : Ctx) (C : NNReal) (K : Finset (Rec gTwo))
    (P : APFPaper6.TiedGrid.St → Finset (Rec gTwo) → Prop)
    {x y : Room} (eq : x.1 = y.1) :
    attainable k C K x P ↔ attainable k C K y P :=
  ⟨available k C K P eq,available k C K P eq.symm⟩

theorem allPaid (C : NNReal) {x y s t : Room} (p q : LocalWord)
    (r : Executes step p s x) (l : Executes step q t y)
    (same : x.1 = y.1) (bill : charge p = charge q)
    {k : Ctx} (w : Word Fr gTwo k) (z : St k) (e : Executes step w x z) :
    ∃ v : St k, Executes step (q.append (loose w)) t v ∧ z.1 = v.1 ∧
      charge (p.append w) = charge (q.append (loose w)) ∧
      (InClass C gTwo s ⟨k,p.append w⟩ ↔ InClass C gTwo t ⟨k,q.append (loose w)⟩) := by
  obtain ⟨v,f,g⟩ := replay w (y := y) e same
  refine ⟨v,(executes_append step _ _ _ _).mpr ⟨_,l,f⟩,g,?_,?_⟩
  · rw [charge_append,charge_append,bill,sameCharge]
  · rw [Close124.fitsAfter C p r,Close124.fitsAfter C q l,bill,sameCharge,
      and_iff_right ⟨_,e⟩,and_iff_right ⟨_,f⟩]

theorem exactSuccessfulFuture (C : NNReal) (x : Room) (w : LocalWord) (z : Room)
    (r : Executes step w x z) {k : Ctx} (t : Word Fr gTwo k) :
    InClass C gTwo x ⟨k,w.append t⟩ ↔ InClass C gTwo x ⟨k,(loose w).append t⟩ := by
  rw [Close124.fitsAfter C w r,Close124.fitsAfter C _ (endpoint w r),sameCharge]

end Seeker.Route208
