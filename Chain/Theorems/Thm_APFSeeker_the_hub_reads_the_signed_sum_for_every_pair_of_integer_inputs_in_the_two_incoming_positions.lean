/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_the_hub_reads_the_signed_sum_for_every_pair_of_integer_inputs_in_the_two_incoming_positions
title: The same pair rule sends the signed sum to the hub for arbitrary integer entries on the two incoming axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: The same pair rule sends the signed sum to the hub for arbitrary integer entries on the two incoming axes. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_four_common_first_ticks_put_both_incoming_terms_at_the_joint_writer

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

open APFPaper6.TwoWaysGrid (swapJ)

theorem sumLaw (a b : ℤ) :
    sendBack (onlyAtJ middle middle (atom 0 (-b) 0 (-a))) hub hub =
    (⟨a+b,0,0,0⟩,Joint203.blank) := by
  simp (config := {decide := true}) [sendBack,tickSecond,tickFirst,swapJ,
    MarkGrid.tickField,MarkWorld.relay,
    onlyAtJ,zeroJ,atom,Joint203.blank]

theorem writeLaw (a b : ℤ) :
    let F := onlyAtJ hub middle (⟨0,a,b,0⟩,Joint203.blank)
    gainPair false (tickFirst 1 (left F) middle middle) = atom 0 (-b) 0 (-a) := by
  simp (config := {decide := true}) [left,tickFirst,swapJ,gainPair,
    MarkGrid.tickField,MarkWorld.relay,
    onlyAtJ,zeroJ,atom,Joint203.blank]

theorem fromColumn (F : JField) (a b : ℤ)
    (h : ∀ p, tickSecond 1 F p middle =
      onlyAtJ hub middle (⟨0,a,b,0⟩,Joint203.blank) p middle) :
    gainPair false (bring F middle middle) = atom 0 (-b) 0 (-a) := by
  unfold bring left
  rw [column 1 (column 0 (column 2 (column 1 h))) middle]
  exact writeLaw a b

theorem relaySum (F : JField) (a b : ℤ)
    (h : ∀ p, tickSecond 1 F p middle =
      onlyAtJ hub middle (⟨0,a,b,0⟩,Joint203.blank) p middle) :
    sendBack (madePairF middle false (bring F)) hub hub =
      (⟨a+b,0,0,0⟩,Joint203.blank) := by
  rw [madePairF,fromColumn F a b h]
  exact sumLaw a b

theorem twoGuards (F : JField) (a b : ℤ)
    (h : ∀ p, tickSecond 1 F p middle =
      onlyAtJ hub middle (⟨0,a,b,0⟩,Joint203.blank) p middle) :
    (gainPair false (bring F middle middle) ≠ zeroJ ↔ a ≠ 0 ∨ b ≠ 0) ∧
    (gainPair true (sendBack (madePairF middle false (bring F)) hub hub) ≠ zeroJ ↔
      a+b ≠ 0) := by
  rw [fromColumn F a b h,relaySum F a b h]
  simp [gainPair,atom,zeroJ,Joint203.blank]
  tauto

end Seeker.Joint205
