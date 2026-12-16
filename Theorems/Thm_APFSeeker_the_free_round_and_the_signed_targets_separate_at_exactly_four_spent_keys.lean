/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_the_free_round_and_the_signed_targets_separate_at_exactly_four_spent_keys
title: The three comparisons separate at exactly four total keys and already differ as standalone continuation profiles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: The three comparisons separate at exactly four total keys and already differ as standalone continuation profiles. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_new_address_tests_the_same_side_at_home_or_the_missing_side_at_the_corner
import Theorems.Thm_APFSeeker_the_even_return_exposes_a_mirror_step_taken_before_the_free_round

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

theorem standalone (C : NNReal) (hc : 1 ≤ C) {x y : Room}
    {p : Bool} {w : Word Fr gTwo gTwo} (bill : extraTest p w) (s : separates x y w) :
    InClass C gTwo x ≠ InClass C gTwo y := by
  intro e
  have a : InClass C gTwo x ⟨gTwo,w⟩ := by
    refine ⟨s.1,?_⟩
    change ((charge w).card : NNReal) ≤ cap C gTwo
    rw [bill.1,Finset.card_singleton,Nat.cast_one]
    exact le_trans hc (le_add_of_nonneg_right (by positivity))
  rw [e] at a
  exact s.2 a.1

theorem boundary (C : NNReal) (hc : 1 ≤ C) (c d : ℤ) (nc : c ≠ 0) (nd : d ≠ 0) :
    let D := move91 served
    let R := signed c d served
    let A := signed c d D
    let B := move91 R
    (paid C R = paid C served ↔ cap C gTwo < 4) ∧
    (paid C A = paid C D ↔ cap C gTwo < 4) ∧
    (paid C B = paid C D ↔ cap C gTwo < 4) ∧
    InClass C gTwo R ≠ InClass C gTwo served ∧
    InClass C gTwo A ≠ InClass C gTwo D ∧
    InClass C gTwo B ≠ InClass C gTwo D := by
  obtain ⟨a,b,k⟩ := compare c d nc
  have e := homeTest c d nd
  have f := edgeTest c d nd
  have h := returnTest c d nd
  exact ⟨threshold a C (cost true).1 e,threshold b C (cost false).1 f,
    threshold k C (cost true).2 h,standalone C hc (cost true).1 e,
    standalone C hc (cost false).1 f,standalone C hc (cost true).2 h⟩
end

end Seeker.Profile210
