/-
APF Foundation Ledger — private research, Seeker 278
name: APFSeeker_every_grid_test_of_the_two_orders_has_the_same_result_at_the_full_prefix_price
title: Every grid observation of two completed histories on the same grid has identical whole word admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and the original joined world, held pair and clock laps on master d43787a4.
statement: Every grid observation of two completed histories on the same grid has identical whole word admission. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_orders_of_the_frame_and_heading_separate_even_under_the_two_part_relay_reading

set_option autoImplicit false

namespace Seeker.Way278

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

/-- Even a coupled knock has a grid action independent of the incoming marks. -/
theorem common {g h : Ctx} (p : Word Fr g h) {x y : St g} {x' y' : St h}
    (e : x.1 = y.1) (left : Executes step p x x') (right : Executes step p y y') :
    x'.1 = y'.1 := by
  induction p with
  | nil =>
    subst x'
    subst y'
    exact e
  | cons f p ih =>
    obtain ⟨_,⟨_,rfl⟩,l⟩ := left
    obtain ⟨_,⟨_,rfl⟩,r⟩ := right
    refine ih ?_ l r
    cases f <;> simp only [act,e]

/-- A fixed grid word may have partial domain. Compare even the successful output,
    including every book entry. This lemma uses no total observation or dispatcher. -/
theorem gridImage {g h : GCtx} (p : Word TiedGrid.Fr g h) (m : MCtx)
    (s : St (g,m)) (P : TiedGrid.St → Prop) :
    (∃ y, Executes step (liftGrid m p) s y ∧ P y.1) ↔
    ∃ d, Executes TiedGrid.step p s.1 d ∧ P d := by
  constructor
  · rintro ⟨y,hy,v⟩
    exact ⟨y.1,((a_grid_word_runs_in_the_one_world_exactly_as_alone m p s.2 s.1 y).mp hy).1,v⟩
  · rintro ⟨d,hd,v⟩
    exact ⟨(d,s.2),(a_grid_word_runs_in_the_one_world_exactly_as_alone m p s.2 s.1 _).mpr
      ⟨hd,rfl⟩,v⟩

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

/-- Full history admission and any predicate on the resulting grid. The predicate
    is a mathematical comparison and need not be an available physical test. -/
theorem paidImage (left : Complete C hr b u x) (right : Complete C hr b v y)
    (eq : x.1 = y.1) {h : GCtx} (p : Word TiedGrid.Fr gTwo.1 h) (P : TiedGrid.St → Prop) :
    let t := liftGrid gTwo.2 p
    (InClass C gTwo (launch b) ⟨_,u.append t⟩ ∧ ∃ z, Executes step t x z ∧ P z.1) ↔
    (InClass C gTwo (launch b) ⟨_,v.append t⟩ ∧ ∃ z, Executes step t y z ∧ P z.1) := by
  intro t
  rw [left.2.2.2.2.2 t,right.2.2.2.2.2 t]
  have img : (∃ z, Executes step t x z ∧ P z.1) ↔ ∃ z, Executes step t y z ∧ P z.1 := by
    rw [gridImage p gTwo.2 x P,gridImage p gTwo.2 y P,eq]
  constructor
  · rintro ⟨⟨_,cap⟩,l⟩
    obtain ⟨z,hz,hP⟩ := img.mp l
    exact ⟨⟨⟨z,hz⟩,cap⟩,z,hz,hP⟩
  · rintro ⟨⟨_,cap⟩,r⟩
    obtain ⟨z,hz,hP⟩ := img.mpr r
    exact ⟨⟨⟨z,hz⟩,cap⟩,z,hz,hP⟩

theorem paidDomain (left : Complete C hr b u x) (right : Complete C hr b v y)
    (eq : x.1 = y.1) {h : GCtx} (p : Word TiedGrid.Fr gTwo.1 h) :
    let t := liftGrid gTwo.2 p
    InClass C gTwo (launch b) ⟨_,u.append t⟩ ↔ InClass C gTwo (launch b) ⟨_,v.append t⟩ := by
  intro t
  have q := paidImage left right eq p (fun _ => True)
  exact ⟨fun l => (q.mp ⟨l,by simpa using ((left.2.2.2.2.2 t).mp l).1⟩).1,
    fun r => (q.mpr ⟨r,by simpa using ((right.2.2.2.2.2 t).mp r).1⟩).1⟩

end Seeker.Way278
