/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_a_common_native_word_cannot_record_a_signed_grid_phase_from_equal_retained_data
title: What a common native word can record from two phased fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5 and the original native B06 grid fragment and word semantics.
statement: Equal starting books imply equal finishing books when the same word runs to completion. A global nonzero phase leaves all literal retained data equal at each matching continuation endpoint.
-/
import Theorems.Thm_APFSeeker_every_native_action_carries_a_common_scalar_through_the_complete_room

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.FieldContinuation
namespace Seeker.RecordPhase135

private theorem bookStep {g h : Ctx} (f : Fr g h) (x y : St g)
    (hb : x.1.1 = y.1.1) : (act f x).1.1 = (act f y).1.1 := by
  cases f with
  | grid _ f =>
    cases f with
    | rd | rdPair | tick1 | tick2 => exact hb
    | mk w p s =>
      exact congrArg (fun b => Function.update b (APFPaper6.TiedGrid.wayRec w _ p s) true) hb
    | mkPair p s =>
      exact congrArg (fun b => Function.update b (APFPaper6.TiedGrid.pairRec _ p s) true) hb
  | marks | knockBoth => exact hb

theorem commonBook {g h : Ctx} (w : Word Fr g h) {x y : St g} {u v : St h}
    (hb : x.1.1 = y.1.1) (rx : Executes step w x u) (ry : Executes step w y v) :
    u.1.1 = v.1.1 := by
  induction w with
  | nil => cases rx; cases ry; exact hb
  | cons f rest ih =>
    obtain ⟨_,⟨_,rfl⟩,rx⟩ := rx
    obtain ⟨_,⟨_,rfl⟩,ry⟩ := ry
    exact ih (bookStep f _ _ hb) rx ry

theorem terminalScale (n : ℤ × ℤ) {g h : Ctx}
    (w : Word Fr g h) (x : St g) :
    terminal w (CornerScalar.state n x) = CornerScalar.state n (terminal w x) := by
  induction w with
  | nil => rfl
  | cons f rest ih =>
    change terminal rest (act f (CornerScalar.state n x)) = _
    rw [actionScale n f x]
    exact ih _

theorem scaledEndpoints (n : ℤ × ℤ) (hn : n ≠ (0,0)) {g h : Ctx}
    (w : Word Fr g h) (x : St g) (v : St h) :
    Executes step w (CornerScalar.state n x) v ↔
      ∃ u, Executes step w x u ∧ v = CornerScalar.state n u := by
  constructor
  · intro run
    obtain ⟨u,ru⟩ := (CornerScalar.word n hn w x).mp ⟨_,run⟩
    exact ⟨u,ru,(Pair083.reached83 w run).symm.trans
      ((terminalScale n w x).trans (congrArg (CornerScalar.state n) (Pair083.reached83 w ru)))⟩
  · rintro ⟨u,ru,rfl⟩
    obtain ⟨v,rv⟩ := (CornerScalar.word n hn w x).mpr ⟨_,ru⟩
    have e := (Pair083.reached83 w rv).symm.trans
      ((terminalScale n w x).trans (congrArg (CornerScalar.state n) (Pair083.reached83 w ru)))
    exact e ▸ rv

theorem allRetained (n : ℤ × ℤ) {g h : Ctx}
    (w : Word Fr g h) (x : St g) {u v : St h} (ru : Executes step w x u)
    (rv : Executes step w (CornerScalar.state n x) v) :
    v = CornerScalar.state n u ∧ (v.1.1,v.2) = (u.1.1,u.2) := by
  have e := (Pair083.reached83 w rv).symm.trans
    ((terminalScale n w x).trans (congrArg (CornerScalar.state n) (Pair083.reached83 w ru)))
  exact ⟨e, e ▸ rfl⟩

theorem noSignedRecord (n : ℤ × ℤ) {g h : Ctx}
    (w : Word Fr g h) (x : St g) {A : Type} {a b : A} (apart : a ≠ b)
    (decode : ((APFPaper6.TiedGrid.Rc → Bool) × APFMark.Words.St h.2) → A) :
    ¬ ∃ u v, Executes step w x u ∧ Executes step w (CornerScalar.state n x) v ∧
      decode (u.1.1,u.2) = a ∧ decode (v.1.1,v.2) = b := by
  rintro ⟨u,v,ru,rv,ea,eb⟩
  exact apart (ea.symm.trans ((congrArg decode (allRetained n w x ru rv).2).symm.trans eb))

end Seeker.RecordPhase135
