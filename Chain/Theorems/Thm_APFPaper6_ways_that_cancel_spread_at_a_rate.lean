/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_ways_that_cancel_spread_at_a_rate
title: Under a supplied rule in which ways cancel, on a plain grid with neighbours only and whole numbers, the spread grows as the square of the number of records and not as the number, it is round, the square of its rate is one over the number of directions of space, and nothing is read beyond what the hops reach; with three directions the largest round ball inside the reach has a third of the square of the hop rate
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 c92e082a4f7ca4fb2f9fcbf2d44fe7c0720b54ed847b41180d77f809f42568bf), kept in Old/ as
 Thm_APFPaper6_ways_that_cancel_spread_at_a_rate_pre-restating_v189_2026-11-21.lean. No declaration is
 changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 2 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_SignedWays; Def_APFPaper6_JointRecordOrder (AtMostHops).
 Thm_APFPaper6_second_order_counts_on_a_grid_are_round (pass 58: ways counted once each have mean squared
 distance n, so no rate). Thm_APFPaper6_a_round_cone_inside_the_reach (pass 58: with two directions the
 largest round cone inside the reach has half the square of the hop rate). The author's ruling of
 2026-11-19 05:17 HST (a way taken once fully round counts as its reverse where two ways meet), cited as
 the reason ways that cancel are in question; NOT typed and NOT used here.
consumes_inputs: none. The rule is SUPPLIED.
statement: (count1, count2, count3) the totals of the rule after t records are t + 1, and that times 2 to
 the t and 3 to the t. (drift2) no drift. (spread1, spread2, spread3) three, six and nine times the total
 of the squared reading are given in closed form; at the start it is the squared length of the reading's
 direction times t (t + 1)(t + 2), times 1, 2 to the t, 3 to the t. (the_signed_spread_is_round) two
 directions with the same square have the same spread. (two_directions_halve_the_square_of_the_rate,
 three_directions_take_a_third) along a row, twice the two-direction spread is 2 to the t times the
 one-direction spread, and three times the three-direction spread is 3 to the t times it.
 (the_signed_total_reads_only_the_diamond) the two-direction total after t records depends on f only at
 points at most t hops away. (a_round_ball_of_a_third_of_the_square_fits,
 no_faster_round_ball_fits) with three directions, a point whose squared distance, tripled, is at most n
 squared has its three numbers totalling at most n whatever their signs; and no faster round ball does.
reading: divided by the total, the spread along a unit direction is t (t + 2) over 3, over 6, over 9. It
 grows as the square of the number of records: a rate. Ways counted once each gave n over 2: no rate
 (pass 58). So cancelling is what makes a cone. The cone is round at the second degree, on a plain grid.
 The square of its rate is 1, a half, a third: one over the number of directions, which is the largest a
 round cone inside the reach can have. And the reach itself is still the diamond.
not_claimed: that the ledger's ways obey this rule; that the ruling of 05:17 HST gives it; a wave in the
 usual sense (no equation in the continuum is typed); the speed of light.
-/
import Definitions.Def_APFPaper6_SignedWays
import Definitions.Def_APFPaper6_JointRecordOrder
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.SignedWays

open APFPaper6.JointRecords

theorem count1 (t : ℕ) (a : ℤ) : signedTotal1 t (fun _ => 1) a = t + 1 := by
  induction t using Nat.twoStepInduction generalizing a with
  | zero => simp [signedTotal1]
  | one => simp [signedTotal1]
  | more n ih0 ih1 =>
    simp only [signedTotal1, ih0, ih1]
    push_cast
    ring

theorem spread1 (t : ℕ) (p a : ℤ) :
    3 * signedTotal1 t (fun x => (p * x) ^ 2) a =
      3 * (t + 1) * (p * a) ^ 2 + p ^ 2 * t * (t + 1) * (t + 2) := by
  induction t using Nat.twoStepInduction generalizing a with
  | zero => simp [signedTotal1]
  | one =>
    simp only [signedTotal1]
    push_cast
    ring
  | more n ih0 ih1 =>
    have h0 := ih0 a
    have h1 := ih1 (a + 1)
    have h2 := ih1 (a - 1)
    simp only [signedTotal1]
    push_cast at h0 h1 h2 ⊢
    linear_combination h1 + h2 - h0

theorem count2 (t : ℕ) (a : ℤ × ℤ) : signedTotal2 t (fun _ => 1) a = 2 ^ t * (t + 1) := by
  induction t using Nat.twoStepInduction generalizing a with
  | zero => simp [signedTotal2]
  | one => simp [signedTotal2]
  | more n ih0 ih1 =>
    simp only [signedTotal2, ih0, ih1]
    push_cast
    ring

theorem drift2 (t : ℕ) (p q : ℤ) (a : ℤ × ℤ) :
    signedTotal2 t (fun v => p * v.1 + q * v.2) a = 2 ^ t * (t + 1) * (p * a.1 + q * a.2) := by
  induction t using Nat.twoStepInduction generalizing a with
  | zero => simp [signedTotal2]
  | one =>
    simp only [signedTotal2]
    push_cast
    ring
  | more n ih0 ih1 =>
    simp only [signedTotal2, ih0, ih1]
    push_cast
    ring

/-- The spread of ways that cancel, with two directions of space. -/
theorem spread2 (t : ℕ) (p q : ℤ) (a : ℤ × ℤ) :
    6 * signedTotal2 t (fun v => (p * v.1 + q * v.2) ^ 2) a =
      2 ^ t * (6 * (t + 1) * (p * a.1 + q * a.2) ^ 2 + (p ^ 2 + q ^ 2) * t * (t + 1) * (t + 2)) := by
  induction t using Nat.twoStepInduction generalizing a with
  | zero => simp [signedTotal2]
  | one =>
    simp only [signedTotal2]
    push_cast
    ring
  | more n ih0 ih1 =>
    have h0 := ih0 a
    have h1 := ih1 (a.1 + 1, a.2)
    have h2 := ih1 (a.1 - 1, a.2)
    have h3 := ih1 (a.1, a.2 + 1)
    have h4 := ih1 (a.1, a.2 - 1)
    dsimp only at h1 h2 h3 h4
    simp only [signedTotal2]
    push_cast at h0 h1 h2 h3 h4 ⊢
    linear_combination h1 + h2 + h3 + h4 - 4 * h0

theorem the_signed_spread_is_round (t : ℕ) (p q r s : ℤ) (h : p ^ 2 + q ^ 2 = r ^ 2 + s ^ 2) :
    signedTotal2 t (fun v => (p * v.1 + q * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) =
      signedTotal2 t (fun v => (r * v.1 + s * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) := by
  have h1 := spread2 t p q ((0 : ℤ), (0 : ℤ))
  have h2 := spread2 t r s ((0 : ℤ), (0 : ℤ))
  rw [h] at h1
  simp only [mul_zero, add_zero] at h1 h2
  linarith

theorem count3 (t : ℕ) (a : ℤ × ℤ × ℤ) : signedTotal3 t (fun _ => 1) a = 3 ^ t * (t + 1) := by
  induction t using Nat.twoStepInduction generalizing a with
  | zero => simp [signedTotal3]
  | one => simp [signedTotal3]
  | more n ih0 ih1 =>
    simp only [signedTotal3, ih0, ih1]
    push_cast
    ring

/-- The spread of ways that cancel, with three directions of space. -/
theorem spread3 (t : ℕ) (p q r : ℤ) (a : ℤ × ℤ × ℤ) :
    9 * signedTotal3 t (fun v => (p * v.1 + q * v.2.1 + r * v.2.2) ^ 2) a =
      3 ^ t * (9 * (t + 1) * (p * a.1 + q * a.2.1 + r * a.2.2) ^ 2 +
        (p ^ 2 + q ^ 2 + r ^ 2) * t * (t + 1) * (t + 2)) := by
  induction t using Nat.twoStepInduction generalizing a with
  | zero => simp [signedTotal3]
  | one =>
    simp only [signedTotal3]
    push_cast
    ring
  | more n ih0 ih1 =>
    have h0 := ih0 a
    have h1 := ih1 (a.1 + 1, a.2.1, a.2.2)
    have h2 := ih1 (a.1 - 1, a.2.1, a.2.2)
    have h3 := ih1 (a.1, a.2.1 + 1, a.2.2)
    have h4 := ih1 (a.1, a.2.1 - 1, a.2.2)
    have h5 := ih1 (a.1, a.2.1, a.2.2 + 1)
    have h6 := ih1 (a.1, a.2.1, a.2.2 - 1)
    dsimp only at h1 h2 h3 h4 h5 h6
    simp only [signedTotal3]
    push_cast at h0 h1 h2 h3 h4 h5 h6 ⊢
    linear_combination h1 + h2 + h3 + h4 + h5 + h6 - 9 * h0

/-- Along a row, two directions of space halve the square of the rate. -/
theorem two_directions_halve_the_square_of_the_rate (t : ℕ) (p : ℤ) :
    2 * signedTotal2 t (fun v => (p * v.1 + 0 * v.2) ^ 2) ((0 : ℤ), (0 : ℤ)) =
      2 ^ t * signedTotal1 t (fun x => (p * x) ^ 2) 0 := by
  have h2 := spread2 t p 0 ((0 : ℤ), (0 : ℤ))
  have h1 := spread1 t p 0
  simp only [mul_zero, add_zero] at h1 h2
  have key : 3 * (2 * signedTotal2 t (fun v => (p * v.1 + 0 * v.2) ^ 2) ((0 : ℤ), (0 : ℤ))) =
      3 * (2 ^ t * signedTotal1 t (fun x => (p * x) ^ 2) 0) := by
    linear_combination h2 - 2 ^ t * h1
  linarith

/-- Along a row, three directions of space take the square of the rate to a third. -/
theorem three_directions_take_a_third (t : ℕ) (p : ℤ) :
    3 * signedTotal3 t (fun v => (p * v.1 + 0 * v.2.1 + 0 * v.2.2) ^ 2) ((0 : ℤ), (0 : ℤ), (0 : ℤ)) =
      3 ^ t * signedTotal1 t (fun x => (p * x) ^ 2) 0 := by
  have h3 := spread3 t p 0 0 ((0 : ℤ), (0 : ℤ), (0 : ℤ))
  have h1 := spread1 t p 0
  simp only [mul_zero, add_zero] at h1 h3
  have key : 3 * (3 * signedTotal3 t (fun v => (p * v.1 + 0 * v.2.1 + 0 * v.2.2) ^ 2)
      ((0 : ℤ), (0 : ℤ), (0 : ℤ))) = 3 * (3 ^ t * signedTotal1 t (fun x => (p * x) ^ 2) 0) := by
    linear_combination h3 - 3 ^ t * h1
  linarith

/-- The total after `t` records reads nothing beyond `t` hops: the reach is still the diamond. -/
theorem the_signed_total_reads_only_the_diamond (t : ℕ) (f g : ℤ × ℤ → ℤ) (a : ℤ × ℤ)
    (h : ∀ x : ℤ × ℤ, AtMostHops (t : ℤ) a x → f x = g x) :
    signedTotal2 t f a = signedTotal2 t g a := by
  induction t using Nat.twoStepInduction generalizing a with
  | zero =>
    simp only [signedTotal2]
    apply h
    unfold AtMostHops
    simp
  | one =>
    simp only [signedTotal2]
    have h1 := h (a.1 + 1, a.2) (by unfold AtMostHops; dsimp only; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    have h2 := h (a.1 - 1, a.2) (by unfold AtMostHops; dsimp only; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    have h3 := h (a.1, a.2 + 1) (by unfold AtMostHops; dsimp only; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    have h4 := h (a.1, a.2 - 1) (by unfold AtMostHops; dsimp only; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    rw [h1, h2, h3, h4]
  | more n ih0 ih1 =>
    simp only [signedTotal2]
    have k0 := ih0 a (by
      intro x hx
      apply h
      unfold AtMostHops at hx ⊢
      push_cast
      omega)
    have k1 := ih1 (a.1 + 1, a.2) (by
      intro x hx
      apply h
      unfold AtMostHops at hx ⊢
      dsimp only at hx
      push_cast at hx ⊢
      omega)
    have k2 := ih1 (a.1 - 1, a.2) (by
      intro x hx
      apply h
      unfold AtMostHops at hx ⊢
      dsimp only at hx
      push_cast at hx ⊢
      omega)
    have k3 := ih1 (a.1, a.2 + 1) (by
      intro x hx
      apply h
      unfold AtMostHops at hx ⊢
      dsimp only at hx
      push_cast at hx ⊢
      omega)
    have k4 := ih1 (a.1, a.2 - 1) (by
      intro x hx
      apply h
      unfold AtMostHops at hx ⊢
      dsimp only at hx
      push_cast at hx ⊢
      omega)
    rw [k0, k1, k2, k3, k4]

/-- With three directions, the round ball with a third of the square of the hop rate lies inside the reach. -/
theorem a_round_ball_of_a_third_of_the_square_fits (n x y z : ℤ) (hn : 0 ≤ n)
    (h : 3 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ n ^ 2) :
    x + y + z ≤ n ∧ x + y - z ≤ n ∧ x - y + z ≤ n ∧ x - y - z ≤ n ∧
      -x + y + z ≤ n ∧ -x + y - z ≤ n ∧ -x - y + z ≤ n ∧ -x - y - z ≤ n := by
  have key : ∀ u v w : ℤ, u ^ 2 = x ^ 2 → v ^ 2 = y ^ 2 → w ^ 2 = z ^ 2 → u + v + w ≤ n := by
    intro u v w hu hv hw
    by_contra hcon
    have hlt : n < u + v + w := lt_of_not_ge hcon
    have h1 : n ^ 2 < (u + v + w) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w)]
  have k1 := key x y z rfl rfl rfl
  have k2 := key x y (-z) rfl rfl (by ring)
  have k3 := key x (-y) z rfl (by ring) rfl
  have k4 := key x (-y) (-z) rfl (by ring) (by ring)
  have k5 := key (-x) y z (by ring) rfl rfl
  have k6 := key (-x) y (-z) (by ring) rfl (by ring)
  have k7 := key (-x) (-y) z (by ring) (by ring) rfl
  have k8 := key (-x) (-y) (-z) (by ring) (by ring) (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem no_faster_round_ball_fits (num den : ℕ) (hnum : 0 < num)
    (hfit : ∀ m n : ℕ, den * (3 * m ^ 2) ≤ num * n ^ 2 → 3 * m ≤ n) : 3 * num ≤ den := by
  by_contra hcon
  obtain ⟨j, rfl⟩ : ∃ j, num = j + 1 := ⟨num - 1, by omega⟩
  have hden : den ≤ 3 * j + 2 := by omega
  have hid : (j + 1) * (6 * j + 5) ^ 2 = (3 * j + 2) * (3 * (2 * j + 2) ^ 2) + (j + 1) := by ring
  have hle : den * (3 * (2 * j + 2) ^ 2) ≤ (j + 1) * (6 * j + 5) ^ 2 := by
    have h1 : den * (3 * (2 * j + 2) ^ 2) ≤ (3 * j + 2) * (3 * (2 * j + 2) ^ 2) :=
      Nat.mul_le_mul_right _ hden
    omega
  have h := hfit (2 * j + 2) (6 * j + 5) hle
  omega

end APFPaper6.SignedWays
