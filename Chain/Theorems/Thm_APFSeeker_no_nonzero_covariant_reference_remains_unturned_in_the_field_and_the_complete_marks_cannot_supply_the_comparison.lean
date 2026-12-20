/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_no_nonzero_covariant_reference_remains_unturned_in_the_field_and_the_complete_marks_cannot_supply_the_comparison
title: A field component can stay fixed only at zero and a fixed mark does not decode the relative reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: A field component can stay fixed only at zero and a fixed mark does not decode the relative reading.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_same_positive_companion_read_can_bracket_both_commands_without_detecting_the_field_turn

set_option autoImplicit false

namespace Seeker.Raw239

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)
open Seeker.Dual238
open APFMark.Inside (knockFirstWire knockSecondWire knockFirst knockSecond)

open APFPaper6.TurnRule3

theorem noFixedPair (u : Num4) :
    let v := APFSib.Links.iTurn u
    ((v.r,v.x) = (u.r,u.x) ↔ u.r = 0 ∧ u.x = 0) ∧
    ((v.y,v.z) = (u.y,u.z) ↔ u.y = 0 ∧ u.z = 0) := by
  dsimp only
  rw [APFSib.Links.iTurn_apply]
  simp only [Prod.mk.injEq]
  constructor <;> constructor <;> rintro ⟨a,b⟩ <;> constructor <;> omega

theorem noFixedEntry (x : Room) (p q : V3) (column : Bool) :
    let pickColumn := fun s : Room =>
      if column then (s.1.2 p q).1 else (s.1.2 p q).2
    let u := pickColumn x
    let v := pickColumn (rotate gTwo x)
    ((v.r,v.x) = (u.r,u.x) ↔ u.r = 0 ∧ u.x = 0) ∧
    ((v.y,v.z) = (u.y,u.z) ↔ u.y = 0 ∧ u.z = 0) := by
  cases column
  · exact noFixedPair (x.1.2 p q).2
  · exact noFixedPair (x.1.2 p q).1

theorem fixedCovariant (r : Room → GaussianInt) (x : Room)
    (law : r (rotate gTwo x) = quarter * r x) :
    r (rotate gTwo x) = r x ↔ r x = 0 := by
  rw [law]
  constructor
  · intro h
    by_contra ne
    exact (show quarter ≠ 1 by decide) (mul_right_cancel₀ ne (h.trans (one_mul _).symm))
  · intro h
    rw [h,mul_zero]

theorem noDecoder (C : NNReal) (j : Fin 2) (y z : Room) (eq : y = rotate gTwo z)
    (diff : referenceAnswer j y ≠ referenceAnswer j z) :
    ¬ ∃ D : (APFPaper6.TiedGrid.Rc → Bool) → Memory → (WordFrom Fr gTwo → Prop) → GaussianInt,
      D y.1.1 y.2 (InClass C gTwo y) = referenceAnswer j y ∧
      D z.1.1 z.2 (InClass C gTwo z) = referenceAnswer j z := by
  rintro ⟨D,h,k⟩
  have same : InClass C gTwo y = InClass C gTwo z := by
    rw [eq]
    exact classSame C gTwo z 1
  rw [same,eq] at h
  exact diff (eq ▸ (h.symm.trans k) : referenceAnswer j y = referenceAnswer j z)

end Seeker.Raw239
