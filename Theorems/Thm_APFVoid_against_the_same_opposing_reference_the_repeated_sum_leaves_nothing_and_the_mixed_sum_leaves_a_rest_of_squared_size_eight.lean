/-
name: APFVoid_against_the_same_opposing_reference_the_repeated_sum_leaves_nothing_and_the_mixed_sum_leaves_a_rest_of_squared_size_eight
title: Against the same opposing reference the repeated sum leaves nothing, and the mixed sum leaves a rest of squared size eight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The two sums are Sib's: the first member's turned array added to itself, or to the second member's.
 1. matched: one fixed wire keeps the sum and makes, from the two ports of the original meet, the opposite of twice the reference.
 2. adds, noCarry: a second fixed wire adds two signed ports; here nothing is carried.
 3. arithmetic, size: what is left is the second term less the reference. It is nought for the repeated sum, and of squared size eight for the mixed.
 4. productZero: read as a product, both rests are nought.
note: Void: the reference changes with the preparation and is the same for both sums of one preparation. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatMakesTheOpposingReferenceTheWireThatAddsAndWhatIsLeft
import Theorems.Thm_APFVoid_the_registered_keeper_run_on_the_finished_sum_changes_no_later_run_and_the_same_question_still_tells_the_two_sums_apart
import Definitions.Def_APFVoid_TheRegisteredKeeperTheWordThatMakesEachSumAndTheQuestionAskedAfterIt

set_option autoImplicit false

namespace Astra.Cancel316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Meet317

open Seeker.Dispatch (Room)

open Seeker.Test231 (allOf)

open APFSib.JointSheets APFSib.TwoSums

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

-- The original meet leaves both X+Y and X-Y. Their sum is twice X.

private theorem eitherBit (s : Room) (u v : Expr) :
    see s (.beside u v) = (see s u || see s v) := rfl

theorem matched (z : Room) :
    let t := runAt meet z
    port (runAt balance t) false = port t false ∧
    port (runAt balance t) true = -(limbs z 0 + limbs z 0) := by
  intro t
  constructor
  · ext i j
    change asInt (see (runAt (layout refSlots) t) (tap 0 i j))
      (see (runAt (layout refSlots) t) (tap 1 i j)) = _
    rw [takeSlot _ _ 0 (by decide),takeSlot _ _ 1 (by decide)]
    rfl
  · ext i j
    change asInt (see (runAt (layout refSlots) t) (tap 2 i j))
      (see (runAt (layout refSlots) t) (tap 3 i j)) = -(limbs z 0 i j + limbs z 0 i j)
    rw [takeSlot _ _ 2 (by decide),takeSlot _ _ 3 (by decide)]
    simp only [refSlots,eitherBit,t,meet,takeSlot _ _ 0 (by decide),
      takeSlot _ _ 1 (by decide),takeSlot _ _ 2 (by decide),takeSlot _ _ 3 (by decide),
      combine,both,invert,limbs]
    cases see z (tap 0 i j) <;> cases see z (tap 1 i j) <;> rfl

-- Add two signed rails. Equal signs can produce 4, stored as 2 on each port.

theorem adds (z : Room) :
    let u := runAt addWire z
    port u false + port u true = port z false + port z true := by
  intro u
  ext i j
  change asInt (see u (tap 0 i j)) (see u (tap 1 i j)) +
    asInt (see u (tap 2 i j)) (see u (tap 3 i j)) =
    asInt (see z (tap 0 i j)) (see z (tap 1 i j)) + asInt (see z (tap 2 i j)) (see z (tap 3 i j))
  simp only [u,addWire,takeSlot _ _ 0 (by decide),takeSlot _ _ 1 (by decide),
    takeSlot _ _ 2 (by decide),takeSlot _ _ 3 (by decide),addSlots,digit,signedTap,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,both,invert,eitherBit,
    show (0:ℕ)+1 = 1 from rfl,show (2:ℕ)+1 = 3 from rfl]
  cases see z (tap 0 i j) <;> cases see z (tap 1 i j) <;>
    cases see z (tap 2 i j) <;> cases see z (tap 3 i j) <;> rfl

theorem noCarry (z : Room) :
    port (runAt addWire (runAt balance (runAt meet z))) true = 0 := by
  ext i j
  change asInt (see _ (tap 2 i j)) (see _ (tap 3 i j)) = 0
  simp only [addWire,balance,meet,takeSlot _ _ 0 (by decide),takeSlot _ _ 1 (by decide),
    takeSlot _ _ 2 (by decide),takeSlot _ _ 3 (by decide),addSlots,digit,signedTap,
    Bool.false_eq_true,if_false,if_true,both,invert,eitherBit,refSlots,combine,
    show (0:ℕ)+1 = 1 from rfl,show (2:ℕ)+1 = 3 from rfl]
  cases see z (tap 0 i j) <;> cases see z (tap 1 i j) <;> rfl

theorem arithmetic (o : Bool) (s : Room) (h : ∀ j, APFPaper5.K1.SideAndRing.held (Seeker.Domain089.context89 s.2 j)) :
    port (balanced o s) false = knockFirst (joint s.2) + turned o (joint s.2) ∧
    port (balanced o s) true = -(knockFirst (joint s.2) + knockFirst (joint s.2)) ∧
    port (result o s) false = residual o (joint s.2) ∧ port (result o s) true = 0 := by
  have m := matched (runAt (forkTwo o) s)
  have a := m.1.trans (the_two_sums o s h)
  have b := m.2
  rw [(the_two_terms o s h).1] at b
  have c := noCarry (runAt (forkTwo o) s)
  have e := adds (balanced o s)
  change port (result o s) false + port (result o s) true =
    port (balanced o s) false + port (balanced o s) true at e
  change port (result o s) true = 0 at c
  change port (balanced o s) false = _ at a
  change port (balanced o s) true = _ at b
  rw [c,add_zero,a,b] at e
  exact ⟨a,b,e.trans (by unfold residual; abel),c⟩

theorem size (o : Bool) (s : Room) :
    squares (residual o (joint s.2)) = if o then 8 else 0 := by
  rw [raw]
  generalize signAt s 0 = u
  generalize signAt s 1 = v
  rcases u with ⟨p,q⟩; rcases v with ⟨a,b⟩
  cases o <;> cases p <;> cases q <;> cases a <;> cases b <;> decide

theorem productZero (o : Bool) (A : JointM) : productReading (residual o A) = 0 := by
  cases o <;> apply Zsqrtd.ext <;> simp [residual,turned,knockFirst,knockSecond,productReading] <;> ring

end Astra.Cancel316
