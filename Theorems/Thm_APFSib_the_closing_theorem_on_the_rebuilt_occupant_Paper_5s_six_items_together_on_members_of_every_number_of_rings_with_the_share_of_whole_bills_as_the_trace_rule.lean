/-
name: APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule
title: The closing theorem on the rebuilt occupant: Paper 5's six items together, on members of every number of rings, with the share of whole bills as the trace rule
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. the_closing_theorem: for every made occupant with capacity for each context's whole drawing, on members of every number of rings:
    every run the bills count is allowed from the reading it starts at and pays its own whole bill; the closed runs' formal sums are the complex matrices;
    items (i) to (iv), with the share of whole bills in place of the paper's outcome probability; item (v), by the whole tensor product, the shares of a state
    of each multiplying; item (vi), every question's event completely positive with no trace growing, and every change a channel; the far end as ruled; and
    every channel approached.
 2. what_is_paid_run_by_run: a payment is the sum over completed runs of each one's bill less half a whole bill.
 3. what_the_closing_theorem_takes_is_met: what it takes is met together.
note: Offered for the Auditor's test. Sib: how often an answer comes is not said, so item (iv) is proved of the share and not of a probability. It is proved from the
 constructions, not by the paper's own steps from S1 to S6, and is no proof of the paper's general theorem. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_AQuestionOfEachOfTwoMembersAskedTogetherAndTheTwoMembersAsACompositeOfTheirFragments
import Theorems.Thm_APFSib_states_and_events_of_two_members_of_one_context_have_the_tensor_products_of_their_matrices_and_the_frame_between_them_is_unitary
import Theorems.Thm_APFSib_every_density_every_finite_measurement_and_every_channel_is_approached_by_the_fragments_states_questions_and_changes_so_the_far_end_as_ruled_holds
import Definitions.Def_APFSib_WhatTwoMembersMakeTogetherTheirStatesAndEventsDoneTogetherAndTheFrameBetweenTheirPairsAndTheContextsRings

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker TensorProduct

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **11. Item (v).** The two members' questions, asked together, are the tensor products of theirs, and the whole tensor
product is there: the frame between them is unitary. -/
theorem the_two_members_compose (m n : ℕ) : ∃ R : APFTarget.CompositeRep (together eps heps T hT m n), APFTarget.KTensor R :=
  ⟨{ RA := sound eps heps (T m) (hT m), RB := sound eps heps (T n) (hT n), RAB := sound eps heps (T (m * n)) (hT (m * n)),
     V := frame m n, isometry := frame_facts.1,
     product_effects := fun q q' => (backOf_both q.N q.L q'.N q'.L q.E q'.E).trans (frame_facts.2.2 _ _) }, frame_facts.2.1⟩

include heps hT in
/-- **12. On a state of each, the share of both is the product of the shares.** -/
theorem shares_of_each_multiply (q : Question (n := m) eps (T m)) (q' : Question (n := n) eps (T n)) (F : Kept m) (G : Kept n) :
    share eps (T (m * n)) (q.N * q'.N) (q.L * q'.L) (eventOfBoth q.E q'.E) (pairsKept F.1 G.1) =
      share eps (T m) q.N q.L q.E F.1 * share eps (T n) q'.N q'.L q'.E G.1 := by
  have real : ∀ {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}, A.PosSemidef → B.PosSemidef → (A * B).trace.im = 0 := fun {k A B} hA hB => by
    have : star (A * B).trace = (A * B).trace := by rw [← trace_conjTranspose, conjTranspose_mul, hA.1, hB.1, trace_mul_comm]
    have := congrArg Complex.im this
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  rw [(the_share_is_a_trace eps heps (T (m * n)) (hT _) _ _ (Nat.mul_pos q.hN q'.hN) (Nat.mul_pos q.hL q'.hL) _
      ⟨pairsKept F.1 G.1, (a_state_of_each_is_a_state_of_both F G).1⟩).1, (the_share_is_a_trace eps heps (T m) (hT _) _ _ q.hN q.hL _ F).1,
    (the_share_is_a_trace eps heps (T n) (hT _) _ _ q'.hN q'.hL _ G).1, (a_state_of_each_is_a_state_of_both F G).2, backOf_both, both_mul, both_trace,
    Complex.mul_re, real (rho_pos _) (backOf_pos _ _ _), zero_mul, sub_zero]

/-- **13. What is paid is whole bills.** A family's payment is the sum, over every completed run, of its bill less half of a
whole bill. -/
theorem what_is_paid_run_by_run (S : Branch n) (P : List (Outs n)) : ownScore eps (T n) S P =
    ((endsOf (T n) (endsAfter S P) S P).map fun z => eps * (marked z).card - eps * (2 * n) / 2).sum := by
  rw [ownScore, runScore]
  generalize endsOf (T n) (endsAfter S P) S P = Z
  induction Z with
  | nil => simp [familyReading, oriented]
  | cons z Z ih => rw [← List.singleton_append, families_side_by_side_add, ih, of_one_it_is_the_bill_less_half_the_whole]; simp

/-- **The closing theorem on the rebuilt occupant.** For any made occupant `M`, floor `e`, capacity that covers each context's
whole drawing, and tests `T`: -/
theorem the_closing_theorem (M : Made) (e : NNReal) (he : (0 : ℝ) < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) :
    -- every run that the fragment's bills count is there, allowed from the reading it starts at, and pays its own whole bill
    (∀ (n : ℕ) (p o : Outs n) (w : List (RMove n)), let l := holdsOf w ++ T n o; let D := marked (doneTo l p)
      (∃ x : StM M n, x.2 = ∅ ∧ readAgainst (M.outs n x.1) = p) ∧ ∀ x : StM M n, x.2 = ∅ → readAgainst (M.outs n x.1) = p →
        CtM M e C n x ⟨n, testWord l D⟩ ∧ calibration e n (resource n ⟨n, testWord l D⟩) = e * D.card) ∧
    -- the readout algebra: the closed runs' formal sums, two of them one when no context tells them apart, are the complex matrices
    (∀ n : ℕ, Function.Surjective (mat n) ∧ ∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) (T n)) ∧
    -- items (i) to (iv) on it: questions are positive contractions, states densities, questions asked together sum to the unit,
    -- and the share of whole bills is the trace rule
    (∀ n : ℕ, APFTarget.ComplexSoundTarget (fragment (n := n) (e : ℝ) he (T n) (hT n)) (Matrix (Fin n) (Fin n) ℂ)) ∧
    -- item (v): two members of one context compose by the whole tensor product, and on a state of each the shares multiply
    (∀ m n : ℕ, (∃ R : APFTarget.CompositeRep (together (e : ℝ) he T hT m n), APFTarget.KTensor R) ∧
      ∀ (q : Question (n := m) (e : ℝ) (T m)) (q' : Question (n := n) (e : ℝ) (T n)) (F : Kept m) (G : Kept n),
        share (e : ℝ) (T (m * n)) (q.N * q'.N) (q.L * q'.L) (eventOfBoth q.E q'.E) (pairsKept F.1 G.1) =
          share (e : ℝ) (T m) q.N q.L q.E F.1 * share (e : ℝ) (T n) q'.N q'.L q'.E G.1) ∧
    -- item (vi): every question's event is completely positive and makes no trace grow, and every change is a channel; and, as
    -- the author ruled the far end, every positive contraction, density and finite measurement, and every unitary turn, is
    -- approached as near as asked
    (∀ n : ℕ, (∀ q : Question (n := n) (e : ℝ) (T n), CompletelyPositive (actOf q.N q.L q.E) ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf q.N q.L q.E Z).trace.re ≤ Z.trace.re) ∧
      APFTarget.ProcessRep (sound (n := n) (e : ℝ) he (T n) (hT n)) (changes (e : ℝ) he (T n) (hT n)) ∧
      APFTarget.StrongTargetAsRuled (fragment (n := n) (e : ℝ) he (T n) (hT n)) (changes (e : ℝ) he (T n) (hT n))) ∧
    -- and every channel is approached by changes, on every state at once
    (∀ (n r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ ε : ℝ, 0 < ε → ∃ p : Change (n := n) (e : ℝ) (T n),
      ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε) := by
  refine ⟨fun n p o w => ⟨?_, fun x hx hr => ?_⟩, fun n => ?_, fun n => ?_, fun m n => ⟨the_two_members_compose (e : ℝ) he T hT m n, ?_⟩, fun n => ⟨fun q => ?_, ?_, ?_⟩, fun n r K hK ε hε => ?_⟩
  · obtain ⟨x, hx⟩ := M.every n (place p)
    exact ⟨(x, ∅), rfl, by rw [hx, every_combination_is_held]⟩
  · have h := the_completed_run M e C hC (holdsOf w ++ T n o) x hx
    rw [hr] at h
    exact h.2
  · have h := the_closed_readout_quotient (e : ℝ) he (T n) (hT n)
    exact ⟨h.1, h.2.1⟩
  · exact ⟨{ R := sound (e : ℝ) he (T n) (hT n), π := AlgHom.id ℝ _, faithful := fun _ _ h => h, effects_in_image := fun q => ⟨_, rfl⟩,
             image_closed_under_i := fun a => ⟨Complex.I • a, rfl⟩ }⟩
  · exact shares_of_each_multiply (e : ℝ) he T hT
  · exact ⟨(every_event_is_completely_positive q.N q.L q.E).2, (the_bills_keep_the_account (e : ℝ) he (T n) (hT n) q.N q.L q.hN q.hL q.E).2.1
      ((the_bills_say (e : ℝ) he (T n) (hT n) q.N q.L q.hN q.hL q.E).1.1 q.most)⟩
  · exact every_change_is_a_channel (e : ℝ) he (T n) (hT n)
  · exact the_far_end_as_ruled (e : ℝ) he (T n) (hT n)
  · exact every_channel_is_approached (e : ℝ) he (T n) (hT n) K hK ε hε

/-- **What it takes is met together.** -/
theorem what_the_closing_theorem_takes_is_met : ∃ (_ : Made) (e : NNReal) (C : ℕ → NNReal) (T : ∀ g : ℕ, Outs g → List (Hold g)),
    (0 : ℝ) < e ∧ (∀ g, e * (2 * g : ℕ) ≤ C g) ∧ ∀ g o, Tests (T g o) o := by
  obtain ⟨M, e, C, T, h, h', h''⟩ := what_K5_takes_is_met
  exact ⟨M, e, C, T, by exact_mod_cast h, h', h''⟩

end APFSib.ClosingOnTheOccupant
