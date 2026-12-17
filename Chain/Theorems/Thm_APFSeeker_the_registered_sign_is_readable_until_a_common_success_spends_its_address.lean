/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_the_registered_sign_is_readable_until_a_common_success_spends_its_address
title: A common successful continuation erases the source distinction exactly when it uses the second way entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: A common successful continuation erases the source distinction exactly when it uses the second way entry. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_common_receiver_drive_reaches_both_K4_actions
import Theorems.Thm_APFSeeker_a_common_native_word_cannot_copy_the_remaining_way_bit

set_option autoImplicit false

namespace Seeker.First224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)

theorem noMarkTransfer {t : Ctx} (u : Word Fr gTwo t) (m : Memory) {y z : St t}
    (p : Executes step u (cut true m) y) (q : Executes step u (cut false m) z) :
    y.2 = z.2 := (separate u p q).1 rfl

theorem noMarkScore (u : Word Fr gTwo gTwo) (m : Memory) (tag : Bool) :
    ¬ ∃ D : Memory → Prop, ∀ a, ∃ z, Executes step u (cut a m) z ∧
      (D z.2 ↔ 0 < Homes223.reading a tag) := by
  rintro ⟨D,h⟩
  obtain ⟨p,e,yes⟩ := h true
  obtain ⟨q,d,no⟩ := h false
  have same := noMarkTransfer u m e d
  rw [same] at yes
  have flip := yes.symm.trans no
  rw [Homes223.exactScore,Homes223.exactScore] at flip
  norm_num at flip

theorem otherKeys {g h : Ctx} (w : Word Fr g h) {x y : St g} {p q : St h}
    (initial : sameExcept x y) (e : Executes step w x p) (d : Executes step w y q) :
    sameExcept p q := by
  have both := separate w e d
  refine ⟨both.2 initial.1,both.1 initial.2.1,?_⟩
  intro k ne
  have yes : p.1.1 k = true ↔ q.1.1 k = true := by
    rw [bookLaw _ e,bookLaw _ d,initial.2.2 k ne]
  exact (show ∀ a b : Bool, (a = true ↔ b = true) → a = b from by decide) _ _ yes

theorem sharp {t : Ctx} (w : Word Fr gTwo t) (tag : Bool) (m : Memory) {p q : St t}
    (e : Executes step w (finish true tag m) p) (d : Executes step w (finish false tag m) q) :
    sameExcept p q ∧ (p = q ↔ packetKey false ∈ charge w) := by
  have rel := otherKeys w (different tag m) e d
  have l : p.1.1 (key false) = true ↔ packetKey false ∈ charge w := by
    rw [bookLaw _ e,finalBit]
    exact or_iff_right (by decide)
  have r : q.1.1 (key false) = true :=
    (bookLaw _ d _).mpr (Or.inl ((finalBit false tag m).mpr rfl))
  refine ⟨rel,⟨fun eq => l.mp (eq.symm ▸ r),?_⟩⟩
  intro usedKey
  refine Prod.ext (Prod.ext ?_ rel.1) rel.2.1
  funext k
  by_cases h : k = key false
  · subst k
    exact (l.mpr usedKey).trans r.symm
  · exact rel.2.2 k h

theorem opposite (a tag : Bool) (m : Memory) :
    (∃ z, Executes step (asked false) (finish a tag m) z) ↔
      Homes223.reading a tag < 0 := by
  rw [readIff, finalBit, Homes223.exactScore]
  cases a <;> norm_num

end Seeker.First224
