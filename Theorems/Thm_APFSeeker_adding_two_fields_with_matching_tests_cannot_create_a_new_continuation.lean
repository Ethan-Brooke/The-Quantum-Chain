/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_adding_two_fields_with_matching_tests_cannot_create_a_new_continuation
title: A sum of two fields with the same available tests has no new successful word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: A sum of two fields with the same available tests has no new successful word. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_step_carries_the_sum_and_every_positive_guard_has_a_supplier

set_option autoImplicit false

namespace Seeker.Next265

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)

theorem cons {g h l : Ctx} (f : Fr g h) (w : Word Fr h l) (x : St g) :
    can (.cons f w) x ↔ runs f x ∧ can w (act f x) := by
  constructor
  · rintro ⟨z,_,⟨a,rfl⟩,b⟩
    exact ⟨a,z,b⟩
  · rintro ⟨a,z,b⟩
    exact ⟨z,_,⟨a,rfl⟩,b⟩

theorem sumWord {g h : Ctx} (w : Word Fr g h) (s : Finset (Rec gTwo))
    (x y : St g) (same : sameOn s x y) (pay : charge w ⊆ s) :
    can w (plus x y) → can w x := by
  induction w with
  | nil => exact fun _ => ⟨x,rfl⟩
  | @cons g h j f w ih =>
    have price : keptFrag gTwo g h f ⊆ s := Finset.Subset.trans Finset.subset_union_left pay
    have next : charge w ⊆ s := Finset.Subset.trans Finset.subset_union_right pay
    have liftCost {u : Ctx} (v : Word Fr h u) (b : charge v ⊆ s) :
        charge (.cons f v) ⊆ s := Finset.union_subset price b
    have r : runs f x ↔ runs f y := by
      have d := same (.cons f (.nil h)) (liftCost _ (Finset.empty_subset _))
      rw [cons,cons] at d
      exact ⟨fun a => (d.mp ⟨a,_,rfl⟩).1,fun a => (d.mpr ⟨a,_,rfl⟩).1⟩
    rw [cons,cons]
    rintro ⟨a,b⟩
    obtain ⟨go,move⟩ := fragment f x y
    have ok : runs f x := (go a).elim id r.mpr
    rw [move] at b
    refine ⟨ok,ih _ _ ?_ next b⟩
    intro u v budget
    have d := same (.cons f v) (liftCost _ budget)
    rwa [cons,cons,and_iff_right ok,and_iff_right (r.mp ok)] at d

theorem weighted {g h : Ctx} (w : Word Fr g h) (x y z : St g)
    (r a b : ℤ × ℤ) (nz : r ≠ (0,0)) (ha : a ≠ (0,0)) (hb : b ≠ (0,0))
    (s : Finset (Rec gTwo)) (pay : charge w ⊆ s) (same : sameOn s y z)
    (k : kept x y)
    (eq : field r x.1.2 = addField (field a y.1.2) (field b z.1.2)) :
    can w x → can w y := by
  have h : sameOn s (state a y) (state b z) := by
    intro l v p
    exact (CornerScalar.word a ha v y).trans ((same v p).trans (CornerScalar.word b hb v z).symm)
  have actEq : state r x = plus (state a y) (state b z) :=
    Prod.ext (Prod.ext k.1 eq) k.2
  intro go
  have run : can w (state r x) := (CornerScalar.word r nz w x).mpr go
  rw [actEq] at run
  exact (CornerScalar.word a ha w y).mp (sumWord w s _ _ h pay run)

end Seeker.Next265
