/-
name: APFVoid_two_histories_that_exchange_tells_apart_only_at_the_middle_meet_at_the_next_knock_so_a_way_back_for_both_forces_one_shared_turn
title: Two histories that exchange tells apart only at the middle meet at the next knock, so a way back for both forces one shared turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. meeting, everyMeeting: two pairs of one product that are not each other changed over are, after one more knock of either on each, the same pair or the same changed over.
 2. returnIff: for a reading that exchange leaves alone, some way back recovers both middle readings exactly when the two middle readings are the same.
 3. returnForcesShared, allSingles: for a reading that adds, that is one shared turn; for any reading, recovery on all single pairs makes it a reading of the product.
note: That a way back exists is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneFurtherKnockOfEitherMemberAndArraysTheSameUpToChangingTheTwoOver
import Theorems.Thm_APFVoid_from_both_original_launches_knocks_can_be_done_after_the_keeper_on_a_pair_and_its_exchange_just_when_the_same_wire_does_them_everywhere

set_option autoImplicit false

namespace Astra.StripReturn316

open APFSib.JointSheets Seeker.Keep233 Astra.ExchangeMates316

/-- The same lift on both branches gives exchanged arrays. Opposite lifts
    give literally equal arrays. The middle arrays themselves differ. -/
theorem meeting : ∀ i j : Bool,
    let u := next i (knockFirst sample)
    let v := next j (knockFirst sample.transpose)
    (u = v ↔ i ≠ j) ∧ (u = v.transpose ↔ i = j) := by decide

/-- Exhaust the sixteen actual ordered preparations. Every extra distinction
    in a product fibre meets at the next cut, up to member exchange. -/
theorem everyMeeting : ∀ a b c d : Signs,
    let A := rawPair a b
    let B := rawPair c d
    productReading A = productReading B → ¬ exchanged A B →
    ∀ i j : Bool, exchanged (next i A) (next j B) := by
  decide +kernel

private theorem readExchange {Y : Type*} (R : JointM → Y)
    (swap : ∀ A, R A.transpose = R A) {A B : JointM} (h : exchanged A B) :
    R A = R B := by
  rcases h with h | h
  · exact congrArg R h
  · exact (congrArg R h).trans (swap B)

/-- Only two return equations. The forward choices may differ and the return
    need only recover the two middle readings, with no law on other inputs. -/
theorem returnIff {Y : Type*} (R : JointM → Y) (swap : ∀ A, R A.transpose = R A)
    (i j : Bool) :
    (∃ back : Y → Y,
      back (R (next i (knockFirst sample))) = R (knockFirst sample) ∧
      back (R (next j (knockFirst sample.transpose))) = R (knockFirst sample.transpose)) ↔
      R (knockFirst sample) = R (knockFirst sample.transpose) := by
  constructor
  · rintro ⟨back,l,r⟩
    have m := meeting i j
    have h : exchanged (next i (knockFirst sample)) (next j (knockFirst sample.transpose)) := by
      by_cases e : i = j
      · exact Or.inr (m.2.mpr e)
      · exact Or.inl (m.1.mpr e)
    exact l.symm.trans ((congrArg back (readExchange R swap h)).trans r)
  · intro h
    exact ⟨fun _ => R (knockFirst sample),rfl,h⟩

theorem returnForcesShared {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (double : ∀ z : G, z+z=0 → z=0) (swap : ∀ A, R A.transpose = R A) (i j : Bool) :
    (∃ back : G → G,
      back (R (next i (knockFirst sample))) = R (knockFirst sample) ∧
      back (R (next j (knockFirst sample.transpose))) = R (knockFirst sample.transpose)) ↔
      ∀ A, R (knockSecond A) = R (knockFirst A) :=
  (returnIff R swap i j).trans (sampleTest R double swap)

/-- The same reasoning applies to arbitrary readings on singles, with no
    additivity, inverse to a fixed forward operation, or heading recovery. -/
theorem allSingles {Y : Type*} (R : JointM → Y) (swap : ∀ A, R A.transpose = R A)
    (recover : ∀ a b c d : Signs, ∃ (i j : Bool) (back : Y → Y),
      back (R (next i (rawPair a b))) = R (rawPair a b) ∧
      back (R (next j (rawPair c d))) = R (rawPair c d)) :
    ∀ a b c d : Signs, productReading (rawPair a b) = productReading (rawPair c d) →
      R (rawPair a b) = R (rawPair c d) := by
  intro a b c d h
  by_cases e : exchanged (rawPair a b) (rawPair c d)
  · exact readExchange R swap e
  · obtain ⟨i,j,back,l,r⟩ := recover a b c d
    exact l.symm.trans ((congrArg back (readExchange R swap (everyMeeting a b c d h e i j))).trans r)

end Astra.StripReturn316
