/-
name: APFSib_the_closing_theorem_whole_the_six_items_the_measurements_asked_exactly_the_only_numbers_that_meet_the_four_conditions_and_how_often_in_shares
title: The closing theorem whole: the six items, the measurements asked exactly, the only numbers that meet the four conditions, and how often in shares
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem whole on the rebuilt occupant, Closet eeb3f3892, 22 December 2026, on the author's word to him of 16:05, "Let's build closing theorem";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_closing_theorem_whole joins, for any made occupant, floor, capacity that covers each context's whole drawing, and tests:
 1. row 4344, the six items of Paper 5's Theorem 38.1, with a share of whole bills in item (iv);
 2. every finite measurement with rational entries is asked exactly;
 3. on one family of preparations the numbers that meet the four conditions of `Chances` are the shares, and no others;
 4. on many copies nearly the whole share is on the records where the yeses come nearly as often as the question's own share.
note: Item (iv) is of a share of whole bills, and not of an outcome probability. No clause says that an answer comes with a chance, or how often. Two members of one
 context are used, and not two occupants at one place, which is P10 and stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_if_numbers_given_to_questions_on_one_family_of_preparations_meet_four_conditions_of_chances_they_are_the_shares_of_whole_bills_and_the_shares_meet_them
import Theorems.Thm_APFSib_on_many_copies_of_a_state_nearly_the_whole_share_is_on_the_records_where_the_yeses_come_nearly_as_often_as_the_questions_own_share
import Definitions.Def_APFSib_WhatIsAskedOfNumbersGivenToQuestionsIfTheyAreToBeChances
import Definitions.Def_APFSib_CopiesOfAStateSideBySideAndTheRecordsCountedByTheirYeses

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

/-- **The closing theorem, whole.** The first part is `the_closing_theorem`: the six items, on the runs and the bills of any made
occupant. The second: every finite measurement with rational entries is asked exactly. The third: numbers given to the questions
on one family of preparations meet what is asked of chances exactly when they are the shares of whole bills. The fourth: on many
copies of a state, the share of the records in which a yes comes nearly as often as the question's own share is nearly the whole. -/
theorem the_closing_theorem_whole (M : Made) (e : NNReal) (he : (0 : ℝ) < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) :
    type_of% (the_closing_theorem M e he C hC T hT) ∧
    (∀ (n k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ o, (Es o).PosSemidef) → (∀ o, Rational (Es o)) → ∑ o, Es o = 1 →
      ∃ (L : ℕ) (E : Fin k → Event n) (hL : 1 ≤ L) (all : ∀ F : Kept n, ∑ o, share (e : ℝ) (T n) 1 L (E o) F.1 = 1),
        ∀ o, backOf (⟨k, 1, L, E, le_rfl, hL, all⟩ : Asked (e : ℝ) (T n)).N L (E o) = Es o) ∧
    (∀ (n : ℕ) (P : Prep n) (chance : Question (n := n) (e : ℝ) (T n) → ℝ),
      Chances (e : ℝ) he (T n) (hT n) chance (alone P) ↔ ∀ q, chance q = share (e : ℝ) (T n) q.N q.L q.E [P.1]) ∧
    ∀ (n : ℕ) (F : Kept n) (N₀ L₀ : ℕ), 1 ≤ N₀ → 1 ≤ L₀ → ∀ Y Z : Event n,
      (∀ G : Kept n, share (e : ℝ) (T n) N₀ L₀ Y G.1 + share (e : ℝ) (T n) N₀ L₀ Z G.1 = 1) → ∀ (N : ℕ) (δ : ℝ), 0 < δ → 1 ≤ N →
        let p := share (e : ℝ) (T n) N₀ L₀ Y F.1
        1 - p * (1 - p) / (N * δ ^ 2) ≤ share (e : ℝ) (T (rings n N)) (N₀ ^ N) (L₀ ^ N) (nearly Y Z p δ N) (copies F N).1 :=
  ⟨the_closing_theorem M e he C hC T hT, fun n k Es hp hr h1 => every_rational_measurement_is_asked (e : ℝ) he (T n) (hT n) k Es hp hr h1,
    fun n P chance => the_only_chances_are_the_shares (e : ℝ) he (T n) (hT n) P chance,
    fun _ F N₀ L₀ h1 h2 Y Z all N δ hδ hN => (how_often_in_shares (e : ℝ) he T hT F N₀ L₀ h1 h2 Y Z all N).2 δ hδ hN⟩

end APFSib.ClosingOnTheOccupant
