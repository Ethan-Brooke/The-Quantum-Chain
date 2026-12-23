/-
name: APFVoid_the_knock_may_be_moved_past_a_delivery_just_when_the_drawn_readings_stay_marked_under_it_at_every_cut_which_the_unknocked_run_already_shows
title: The knock may be moved past a delivery just when the drawn readings stay marked under it at every cut, which the unknocked run already shows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. earlyExactly: from a room whose drawn readings are marked, the knock and then the word runs just when, at every cut of the unknocked run, the book
    drawn so far reads marked under the carried knock.
 2. fromBase: so if the unknocked run is made and passes that check, the two histories have every later run alike.
note: The check uses the unknocked run alone. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheCheckOfTheBookAtEveryCutOfTheUnknockedRun
import Theorems.Thm_APFVoid_a_knock_before_a_delivery_and_the_carried_knock_after_it_have_the_same_records_the_same_bill_and_every_later_run_alike

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

private theorem seenValid (m : Made) {g : ℕ} {u v : StM m g} (h : seen m u = seen m v) :
    valid m u ↔ valid m v := by
  have o := congrArg Prod.fst h
  have b := congrArg (fun z : APFSib.HeldRingWorld.St g => z.2) h
  change m.outs g u.1 = m.outs g v.1 at o
  unfold valid; rw [o,show u.2=v.2 from b]

private theorem onlyNext (m : Made) {g h : ℕ} (f : Fr g h) {x : StM m g} {y : StM m h}
    (run : stepM m g h f x y) : y = advance m f x := by
  cases f <;> exact run.1

private theorem nextGuard (m : Made) {g h : ℕ} (f : Fr g h) (x : StM m g) (v : valid m x) :
    stepM m g h f x (advance m f x) ↔ valid m (advance m f x) := by
  constructor
  · intro e
    exact staysValid m (Word.single f) ⟨_,e,rfl⟩ v
  · intro next
    cases f with
    | hold t => exact ⟨rfl,fun i hi => (next i hi).trans (v i hi).symm⟩
    | draw i => exact ⟨rfl,next i (Finset.mem_insert_self _ _)⟩

private theorem nextShift (m : Made) {g h : ℕ} (f : Fr g h) (S : Fin (g+1) → Bool)
    (x y : StM m g) (rel : seen m y = seen m (shifted m S x)) :
    seen m (advance m f y) = seen m (shifted m (moveSet f S) (advance m f x)) := by
  have o : m.outs g y.1 = (knock S).act (m.outs g x.1) :=
    (congrArg Prod.fst rel).trans (m.acts g _ _)
  have b : y.2 = x.2 := congrArg (fun z : APFSib.HeldRingWorld.St g => z.2) rel
  cases f with
  | draw i =>
    have out : m.outs g y.1 = m.outs g (m.act g (knock S) x.1) := congrArg Prod.fst rel
    exact Prod.ext out (congrArg (insert i) b)
  | hold t =>
    apply Prod.ext
    swap
    · exact b
    change m.outs _ (m.act _ t y.1) = m.outs _ (m.act _ _ (m.act _ t x.1))
    rw [m.acts,m.acts,m.acts,o,throughHold]
    rfl

private theorem tests (m : Made) {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool)
    (x y : StM m g) (e : seen m y = seen m (shifted m S x)) :
    checks m w S x ↔ valid m y ∧ ∃ b, Executes (stepM m) w y b := by
  induction w with
  | nil => exact ⟨fun a => ⟨(seenValid m e).mpr a,y,rfl⟩,fun a => (seenValid m e).mp a.1⟩
  | cons f tail ih =>
    have n := ih (moveSet f S) (advance m f x) (advance m f y) (nextShift m f S x y e)
    change (valid m (shifted m S x) ∧ _) ↔ _
    rw [← seenValid m e,n]
    constructor
    · rintro ⟨v,v',b,go⟩
      exact ⟨v,b,_,(nextGuard m f y v).mpr v',go⟩
    · rintro ⟨v,b,z,step,rest⟩
      have zEq := onlyNext m f step
      subst z
      exact ⟨v,(nextGuard m f y v).mp step,b,rest⟩

theorem earlyExactly (m : Made) {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool)
    (x : StM m g) (v : valid m x) :
    checks m w S x ↔ ∃ b, Executes (stepM m) ((localStep S).append w) x b := by
  let y := shifted m S x
  have t := tests m w S x y rfl
  constructor
  · intro c
    obtain ⟨vy,b,go⟩ := t.mp c
    have k := (nextGuard m (.hold (knock S)) x v).mpr vy
    exact ⟨b,(executes_append _ _ _ _ _).mpr ⟨y,⟨_,k,rfl⟩,go⟩⟩
  · rintro ⟨b,go⟩
    obtain ⟨mid,one,rest⟩ := (executes_append _ _ _ _ _).mp go
    obtain ⟨a,step,tail⟩ := one
    have aEq := onlyNext m _ step
    cases tail
    rw [aEq] at step rest
    exact t.mpr ⟨(nextGuard m (.hold (knock S)) x v).mp step,b,rest⟩

theorem fromBase (m : Made) {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool)
    (x : StM m g) (v : valid m x) {a : StM m h} (base : Executes (stepM m) w x a)
    (c : checks m w S x) (eps : NNReal) (C : ℕ → NNReal) {k : ℕ} (u : Word Fr h k) :
    CtM m eps C g x ⟨k,((localStep S).append w).append u⟩ ↔
    CtM m eps C g x ⟨k,(w.append (localStep (carried w S))).append u⟩ := by
  obtain ⟨b,go⟩ := (earlyExactly m w S x v).mp c
  obtain ⟨y,early,acted⟩ := (executes_append _ _ _ _ _).mp go
  exact sameFuture m w S v early base acted eps C u

end Astra.DeliveredKnock
