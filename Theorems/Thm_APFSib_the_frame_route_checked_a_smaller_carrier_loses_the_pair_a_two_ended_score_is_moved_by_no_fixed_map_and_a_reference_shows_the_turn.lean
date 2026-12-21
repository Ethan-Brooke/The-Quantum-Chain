/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFSib_the_frame_route_checked_a_smaller_carrier_loses_the_pair_a_two_ended_score_is_moved_by_no_fixed_map_and_a_reference_shows_the_turn
title: The frame route checked: a smaller carrier loses the pair, a two-ended score is moved by no fixed map, and a reference shows the turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet d295cad, 17cd862 and the check of 13:45, 21 December 2026; carried on her yes of MSG 646 §5 and
 the author's "Yes - proceed as advised" of 15:00. The bound name that the gate reserves is renamed V. Definitions and
 theorems stand in separate files; no statement is changed.
status: PROVED (standard axioms).
statement: in words.
 1. On any carrier, a joint that reads sums and turns forward with either way is one linear reading of the pair.
 2. The joint that keeps only the first entry reads the raw joint additively, turns forward with either way and holds
    only values at pairs, and it reads two different pairs alike.
 3. A two-ended score is moved by a knock, and by no fixed map.
 4. In the arithmetic of the 093 rules, a common turn is not seen bare, and is seen against the occupied reference.
 5. Real probes do not tell a number from its mirror; an oriented probe does.
note: So the forward clause can be said of the joint only, and a wording of P10 must say that the pair is held. It
 corrects Sib 644 and 645. P10 stays counted, once, at pairOf.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AJointOfTwoWaysThatTurnsForwardWithEitherWayAndReadsSumsItsRawJointAndASmallerCarrier
import Theorems.Thm_APFSib_with_sums_read_as_sums_the_forward_clause_at_the_joint_makes_every_joint_one_fixed_reading_of_pairOf_it_restates_P10s_turn_and_does_not_derive_it
import Theorems.Thm_APFSib_given_the_forward_clause_an_additive_reading_of_the_raw_joint_reads_sums_and_a_joint_that_holds_only_sums_of_pairs_keeps_the_pair_by_Orzech
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.FrameCheck

open APFSib.FrameP10 APFSib.FrameP10Residue

open scoped BigOperators

section AnyCarrier

variable {M : Type*} [AddCommGroup M] [Module G M]

theorem multiples (f : Way →+ M) (hf : ∀ a, f (iG • a) = iG • f a) (c : G) (a : Way) :
    f (c • a) = c • f a := by
  have hc : c = (c.re : G) + (c.im : G) * iG := by ext <;> simp [iG]
  have hs : c • a = c.re • a + c.im • (iG • a) := by
    conv_lhs => rw [hc]
    rw [add_smul, mul_smul]; simp [Int.cast_smul_eq_zsmul]
  rw [hs, map_add, map_zsmul, map_zsmul, hf]
  conv_rhs => rw [hc]
  rw [add_smul, mul_smul]; simp [Int.cast_smul_eq_zsmul]

theorem a_joint_on_any_carrier (B : Way → Way → M)
    (hl : ∀ a a' b, B (a + a') b = B a b + B a' b) (hr : ∀ a b b', B a (b + b') = B a b + B a b') :
    ((∀ a b, B (iG • a) b = iG • B a b) ∧ ∀ a b, B a (iG • b) = iG • B a b) ↔
      ∃ L : JointG →ₗ[G] M, ∀ a b, B a b = L (outer a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    let Bl : Way → (Way →+ M) := fun a => AddMonoidHom.mk' (B a) (hr a)
    let Br : Way → (Way →+ M) := fun b => AddMonoidHom.mk' (fun a => B a b) (fun a a' => hl a a' b)
    refine ⟨through (fun s t => B (unitWay s) (unitWay t)), fun a b => ?_⟩
    have ea : B a b = ∑ s, a s • B (unitWay s) b := by
      conv_lhs => rw [way_decomp a]
      rw [show B (∑ s, a s • unitWay s) b = Br b (∑ s, a s • unitWay s) from rfl, map_sum]
      exact Finset.sum_congr rfl fun s _ => multiples (Br b) (fun a => h1 a b) _ _
    have eb : ∀ s, B (unitWay s) b = ∑ t, b t • B (unitWay s) (unitWay t) := by
      intro s
      conv_lhs => rw [way_decomp b]
      rw [show B (unitWay s) (∑ t, b t • unitWay t) = Bl (unitWay s) (∑ t, b t • unitWay t) from rfl,
        map_sum]
      exact Finset.sum_congr rfl fun t _ => multiples (Bl (unitWay s)) (fun b => h2 _ b) _ _
    rw [ea]
    show _ = ∑ s, ∑ t, (a s * b t) • B (unitWay s) (unitWay t)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eb s, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [smul_smul]
  · rintro ⟨L, hL⟩
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [hL, hL, the_pair_meets_the_frame.2.first, map_smul]
    · rw [hL, hL, the_pair_meets_the_frame.2.second, map_smul]

end AnyCarrier

open APFPaper6.TwoWays in
theorem sums_of_pairs_alone_do_not_keep_the_pair :
    (∀ a b, firstEntryRaw (rawW a b) = firstEntry a b) ∧
    (∀ a b, firstEntry (iG • a) b = iG * firstEntry a b) ∧
    (∀ a b, firstEntry a (iG • b) = iG * firstEntry a b) ∧
    (∀ z : G, ∃ a b, firstEntry a b = z) ∧
    (∃ a b a' b' : APFPaper6.TurnRule3.Num4, pairOf a b ≠ pairOf a' b' ∧
      firstEntry (toWay a) (toWay b) = firstEntry (toWay a') (toWay b')) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun z => ⟨fun _ => z, fun _ => 1, ?_⟩,
    ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, ?_, ?_⟩
  · ext <;> simp [firstEntryRaw, rawW, rawBlock, firstEntry] <;> ring
  · simp [firstEntry]; ring
  · simp [firstEntry]; ring
  · simp [firstEntry]
  · intro h
    have := congrArg (fun J => J.1.y) h
    simp [pairOf, cmul] at this
  · simp [firstEntry, toWay]

open APFSib.K2Readout Matrix in
theorem score_at_a_unit {n : ℕ} (x : Fin n → ℂ) (j : Fin n) :
    twoEnded x (Pi.single j 1) 1 = (x j).re := by
  show (star (Pi.single j 1 : Fin n → ℂ) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x)).re = _
  have hs : star (Pi.single j 1 : Fin n → ℂ) = Pi.single j 1 := by
    funext k; by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [one_mulVec, hs, single_dotProduct, one_mul]

open APFSib.K2Readout in
/-- **A two-ended score is moved by a knock, and by no fixed map of the score.** -/
theorem no_fixed_map_moves_a_score {n : ℕ} (j : Fin n) :
    ¬ ∃ T : ℝ → ℝ, ∀ x : Fin n → ℂ,
      twoEnded (Complex.I • x) (Pi.single j 1) 1 = T (twoEnded x (Pi.single j 1) 1) := by
  rintro ⟨T, hT⟩
  have h0 := hT 0
  have h1 := hT (Pi.single j Complex.I)
  simp only [score_at_a_unit] at h0 h1
  simp at h0 h1
  rw [← h0] at h1
  norm_num at h1

theorem a_reference_shows_the_turn :
    (∀ a b : G, bare (iG * a) (iG * b) ↔ bare a b) ∧
    ¬ referenced 4 0 ∧ referenced (iG * 4) (iG * 0) := by
  refine ⟨fun a b => ?_, by simp [referenced], ?_⟩
  · unfold bare
    rw [← mul_add]
    have hi : iG ≠ 0 := by intro h; have := congrArg Zsqrtd.im h; simp [iG] at this
    exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h h0 => (mul_ne_zero hi h) h0⟩
  · intro h
    have := congrArg Zsqrtd.re h
    simp [iG] at this

/-- Against every real probe, a number and its mirror answer alike. -/
theorem real_probes_do_not_show_the_hand (z : G) (r : ℤ) :
    referenced z (r : G) ↔ referenced (star z) (r : G) := by
  unfold referenced
  rw [not_iff_not]
  constructor <;> intro h
  · have h1 := congrArg Zsqrtd.re h
    have h2 := congrArg Zsqrtd.im h
    simp at h1 h2
    ext <;> simp [h1, h2]
  · have h1 := congrArg Zsqrtd.re h
    have h2 := congrArg Zsqrtd.im h
    simp at h1 h2
    ext <;> simp [h1, h2]

/-- An oriented probe tells a number from its mirror, whenever they differ. -/
theorem an_oriented_probe_shows_the_hand (z : G) (hz : star z ≠ z) :
    ¬ referenced z (4 - z) ∧ referenced (star z) (4 - z) := by
  refine ⟨by simp [referenced], fun h => hz ?_⟩
  linear_combination h

end APFSib.FrameCheck
