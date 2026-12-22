/-
name: APFVoid_on_the_sixteen_entry_bank_of_one_receiver_the_offers_after_the_chosen_meeting_are_the_opposite_pairs_in_both_assignments_of_the_two_tests
title: On the sixteen-entry bank of one receiver the offers after the chosen meeting are the opposite pairs, in both assignments of the two tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, Closet 4bef26e9a, void/raw-crossed-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 One served receiver, its two banks of two signs, and a bank of sixteen entries computed from them. A test is a sum or a difference on one member with
 a coordinate on the other, and either member may supply the sum.
 1. metBits, panelValue, seedBits: what the source wire, the chosen meeting and the panel of four flags leave in the bank.
 2. menu: on all sixteen starting sign patterns, with the meeting, a flag is lit exactly when the two labels are opposite. With no meeting all four
    are lit. With no meeting and one lower way knocked, one assignment leaves one label for the first member and the other leaves all four.
 3. report: the panel run from any state whose rings are held shows just that table.
note: Void: the meeting is a chosen one, and the two banks of one receiver supply the signs. The flags say which offers are open. They select no outcome, and no frequency is given. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSixteenEntryBankTheChosenMeetingThePanelOfFourFlagsAndTheTableOfLitFlags

set_option autoImplicit false

namespace Astra.RawCrossed316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Lead Local see tap layout runAt wireAt applyWire weaken)

open APFMark.Inside (twoModulators)

open Seeker.Reuse116 (remaining)

-- Two ways for each member. Each entry retains its full two-by-two raw sign block.

theorem drawBits (f : Bank Expr) (s : Room) (i j u v : Bool) :
    bits (runAt (drawBank f) s) i j u v = see s (f i j u v) := by
  cases i <;> cases j <;> cases u <;> cases v <;>
    apply Seeker.Meet317.takeSlot <;> decide

-- The upper and lower ways are taken from the very same source bank. On
-- the calibration control the lower way uses its actual feedback tap.

private theorem seeOr (s : Room) (u v : Expr) :
    see s (.beside u v) = (see s u || see s v) := rfl

theorem metBits (s : Room) (on : Bool) : bits (runAt (interaction on) s) =
    (if on then meeting Bool.not (bits s) else bits s) := by
  funext i j u v
  cases on <;> simp only [interaction, Bool.false_eq_true, if_false, if_true, drawBits]
  · rfl
  · cases i <;> cases j <;> cases u <;> cases v <;> rfl

theorem panelValue (s : Room) (right a b : Bool) : shown (runAt (panel right) s) a b =
    signal Bool.not (fun x y => decide (x = y)) Bool.or (bits s) right a b := by
  unfold shown panel
  rw [drawBits]
  cases right <;> cases a <;> cases b <;>
    simp [signal, seeOr, Seeker.Meet317.eqSignBit, bits, flip, quarter,
      Seeker.Meet317.invert] <;> congr 12

theorem seedBits (s : Room) (held : ∀ j, APFPaper5.K1.SideAndRing.held (Seeker.Domain089.context89 s.2 j))
    (k : Bool) : bits (runAt (sourceWire k) s) = seed k (signAt s 0) (signAt s 1) := by
  have left (i u : Bool) : see s (Seeker.Meet317.leftTap (k && i) (ix u)) =
      component u (if k && i then spin (signAt s 0) else signAt s 0) := by
    cases h : k && i <;> cases u
    · exact congrArg Prod.fst (Seeker.Meet317.tapValues s false).1
    · exact congrArg Prod.snd (Seeker.Meet317.tapValues s false).1
    · exact congrArg Prod.fst ((Seeker.Meet317.tapValues s true).1.trans (signTurn s held 0))
    · exact congrArg Prod.snd ((Seeker.Meet317.tapValues s true).1.trans (signTurn s held 0))
  have right (v : Bool) : see s (Seeker.Meet317.rightTap false (ix v)) = component v (signAt s 1) := by
    cases v
    · exact congrArg Prod.fst (Seeker.Meet317.tapValues s false).2
    · exact congrArg Prod.snd (Seeker.Meet317.tapValues s false).2
  funext i j u v
  rw [sourceWire, drawBits, Seeker.Meet317.eqSignBit, left, right]
  rfl

/-- All three calibrations on all sixteen starting sign patterns, both
    assignments of phase to member, and all four offered outcomes. -/
theorem menu (p q : Signs) (right a b : Bool) :
    lamp false true right a b p q = decide (a ≠ b) ∧
    lamp false false right a b p q = true ∧
    lamp true false right a b p q = (right || a) := by
  revert p q right a b
  decide

theorem report (s : Room) (held : ∀ j, APFPaper5.K1.SideAndRing.held (Seeker.Domain089.context89 s.2 j))
    (k on right a b : Bool) :
    shown (screened s k on right) a b = lamp k on right a b (signAt s 0) (signAt s 1) := by
  rw [screened,panelValue,prepared,metBits,seedBits s held]
  rfl

end Astra.RawCrossed316
