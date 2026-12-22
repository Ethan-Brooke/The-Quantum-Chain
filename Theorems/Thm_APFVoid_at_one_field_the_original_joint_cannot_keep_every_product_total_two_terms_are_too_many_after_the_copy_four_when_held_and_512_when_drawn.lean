/-
name: APFVoid_at_one_field_the_original_joint_cannot_keep_every_product_total_two_terms_are_too_many_after_the_copy_four_when_held_and_512_when_drawn
title: At one field the original joint cannot keep every product total: two terms are too many after the copy, four when held, and 512 when drawn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original joint can keep of finite sums, Closet c1c7d4b32, void/joint-finish-316-363, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For histories from one start that end with one and the same field, where any later word may be the test.
 1. countBound: if every two different totals of n terms can be told apart, there are at least (n+1) times (n+1) different paid futures.
 2. heldBound, heldFour: with both rings held there are at most 16, so four terms are too many. With m fields there are at most 16 m.
 3. drawnBound, drawn512: with both cells drawn and all eighteen interior values kept there are at most 262,144, so 512 terms are too many.
 4. copyTwo: after the exchange and copy of 316 there are at most four, so two terms are too many.
note: So the premise recovers of APFVoid row 4313, asked for lists of every length, is not met at these cuts of the original room with one field. A carrier that
 grows is not excluded. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 stays counted,
 once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_WhatItIsToKeepEveryProductTotalOfNTermsAndTheEighteenInteriorValues
import Theorems.Thm_APFVoid_lists_of_n_held_sign_pairs_reach_at_least_n_plus_one_squared_different_product_totals
import Theorems.Thm_APFVoid_from_both_original_launches_and_all_sixteen_settings_exchange_is_unseen_until_a_first_knock_and_then_the_kept_sign_sees_it_in_eight
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Definitions.Def_APFVoid_FourSignPairsTheListOfNPairsAtEachPairOfNumbersAndTheTwoDiagonalCoordinatesOfATotal
import Definitions.Def_APFVoid_WhenTwoHistoriesHaveEveryLaterRunAlike
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation

set_option autoImplicit false

namespace Astra.JointTotals316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local)

open Seeker.Odds313 (Pattern patternOf)

open Astra.ExchangeMates316 (futures rawSum)

open Astra.ExchangeMates316.Families (product)

open Astra.Apparatus316 (coarseRoom coarseWord)

variable {C : NNReal} {hr : Respects C} {x : Room}

theorem countBound {n : ℕ} {words : Index n → Local} (exactness : separates C x n words)
    {K : Type*} [Fintype K] (code : Index n → K)
    (complete : ∀ p q, code p = code q → futures C x (words p) (words q)) :
    (n+1)*(n+1) ≤ Fintype.card K := by
  have injective : Function.Injective code := fun p q h =>
    different n (exactness p q (complete p q h))
  simpa [Index] using Fintype.card_le_of_injective code injective

/-- A grid label need only determine the field, allowing the bound to quantify
    how many different fields a successful implementation would require. -/
theorem heldBound {n : ℕ} {words : Index n → Local} {ends : Index n → Room}
    (runs : ∀ p, paid C hr x (words p) (ends p))
    {G : Type*} [Fintype G] (label : Index n → G)
    (field : ∀ p q, label p=label q → (ends p).1=(ends q).1)
    (exactness : separates C x n words) : (n+1)*(n+1) ≤ Fintype.card G * 16 := by
  let code (p : Index n) : G × Pattern := (label p, patternOf (ends p))
  have h := countBound exactness code (by
    intro p q eq k test
    have g := field p q (congrArg Prod.fst eq)
    have agree := (Seeker.Held320.samePattern (runs p) (runs q) g (congrArg Prod.snd eq)).2.1
    exact Iff.of_eq (congrFun agree ⟨k,test⟩))
  simpa [Pattern,Signs] using h

theorem heldFour {words : Index 4 → Local} {ends : Index 4 → Room}
    (runs : ∀ p, paid C hr x (words p) (ends p)) (field : ∀ p q, (ends p).1=(ends q).1) :
    ¬ separates C x 4 words := by
  intro h
  have q := heldBound runs (fun _ => ()) (fun p q _ => field p q) h
  norm_num at q

theorem drawnBound {n : ℕ} {words : Index n → Local} {ends : Index n → Room}
    (runs : ∀ p, Seeker.Persistence307.paid C hr x (words p) (ends p)) (own : ∀ p, drawn (ends p))
    {G : Type*} [Fintype G] (label : Index n → G)
    (field : ∀ p q, label p=label q → (ends p).1=(ends q).1)
    (exactness : separates C x n words) : (n+1)*(n+1) ≤ Fintype.card G * 262144 := by
  let code (p : Index n) : G × (Fin 18 → Bool) := (label p,bits (ends p))
  have h := countBound exactness code (by
    intro p q eq k test
    have g := field p q (congrArg Prod.fst eq)
    have mem : bits (ends p)=bits (ends q) := congrArg Prod.snd eq
    have agree : ReturnTest.agrees (ends p) (ends q) :=
      ⟨g,fun j => (own p j).trans (own q j).symm,fun j => congrFun mem j⟩
    rw [(runs p).2.2.2.2.2 test,(runs q).2.2.2.2.2 test]
    exact and_congr (Seeker.Return297.moves test agree).2 Iff.rfl)
  simpa using h

theorem drawn512 {words : Index 512 → Local} {ends : Index 512 → Room}
    (runs : ∀ p, Seeker.Persistence307.paid C hr x (words p) (ends p)) (own : ∀ p, drawn (ends p))
    (field : ∀ p q, (ends p).1=(ends q).1) : ¬ separates C x 512 words := by
  intro h
  have q := drawnBound runs own (fun _ => ()) (fun p q _ => field p q) h
  norm_num at q

/-- The same copy used in 316 leaves only four paid profiles at a held cut. -/
theorem copyTwo {prefixes : Index 2 → Local} {rooms : Index 2 → Room}
    (runs : ∀ p, paid C hr x ((prefixes p).append coarseWord) (coarseRoom (rooms p)))
    (field : ∀ p q, (rooms p).1=(rooms q).1) :
    ¬ separates C x 2 (fun p => (prefixes p).append coarseWord) := by
  intro h
  have bound := countBound h (fun p => signAt (coarseRoom (rooms p)) 1) (by
    intro p q eq k test
    have agree := Seeker.Held320.twinsEqual (runs p) (runs q) (field p q) eq
    exact Iff.of_eq (congrFun agree ⟨k,test⟩))
  norm_num [Signs] at bound

end Astra.JointTotals316
