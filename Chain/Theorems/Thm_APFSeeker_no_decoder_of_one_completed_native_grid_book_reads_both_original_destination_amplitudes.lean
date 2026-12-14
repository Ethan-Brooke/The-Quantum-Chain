/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_no_decoder_of_one_completed_native_grid_book_reads_both_original_destination_amplitudes
title: One completed fixed word retains the same grid book on the original two field controls
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5 and the original native B06 grid fragment and word semantics.
statement: From the two actual 134 reached finishes, every fixed word that executes on both produces identical grid books despite unequal signed first-port amplitudes, even for words that use mark and coupled fragments.
-/
import Theorems.Thm_APFSeeker_a_common_native_word_cannot_record_a_signed_grid_phase_from_equal_retained_data
import Theorems.Thm_APFSeeker_one_counted_four_lap_crossing_has_both_phase_responses_on_the_original_prepared_receiver

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open Seeker.Match128 (finished)
open Seeker.NativeFlight134 (endRoom number)
open Seeker.Pair083 (named83)
namespace Seeker.RecordPhase135

private theorem lapBook (side : Bool) (n : ℕ) (x : Dispatch.Room) :
    (NativeFlight134.advance side n x).1.1 = x.1.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg Prod.fst (FieldLap130.kept side _)).trans ih

private theorem endBook (x : Dispatch.Room) : (endRoom x).1.1 = x.1.1 :=
  (lapBook false 4 _).trans (lapBook true 4 x)

theorem originalBooks :
    (endRoom (finished false named83)).1.1 =
      (endRoom (act knock (finished false named83))).1.1 := by
  rw [endBook,endBook]
  rfl

theorem originalCompletedBook {h : Ctx} (w : Word Fr gTwo h) {u v : St h}
    (one : Executes step w (endRoom (finished false named83)) u)
    (two : Executes step w (endRoom (act knock (finished false named83))) v) :
    u.1.1 = v.1.1 := commonBook w originalBooks one two

theorem noOriginalSignedBook {h : Ctx} (w : Word Fr gTwo h)
    (decode : (APFPaper6.TiedGrid.Rc → Bool) → GaussianInt) :
    let x := endRoom (finished false named83)
    let y := endRoom (act knock (finished false named83))
    ¬ ∃ u v, Executes step w x u ∧ Executes step w y v ∧
      decode u.1.1 = number (Field134.port x.1.2) ∧
      decode v.1.1 = number (Field134.port y.1.2) := by
  intro x y
  rintro ⟨u,v,ru,rv,hx,hy⟩
  have eq := hx.symm.trans ((congrArg decode (originalCompletedBook w ru rv)).trans hy)
  change number (Field134.port (endRoom (finished false named83)).1.2) =
    number (Field134.port (endRoom (act knock (finished false named83))).1.2) at eq
  rw [CountedCrossing134.measuredPair.1,CountedCrossing134.turnedPair.1] at eq
  exact (by decide : number (-1024,-512) ≠ number (512,-1024)) eq

end Seeker.RecordPhase135
