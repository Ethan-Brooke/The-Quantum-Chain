/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_pairs_of_ways_and_the_signed_weight
title: With two directions the turn rule carries one signed weight exactly and does not carry the plain weight: the pair total signed by the end's heading is minus three to the number of records for a start with itself and nothing for two different starts; the plain weight from one start is 5, 25 and 157 after one, two and three records
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 f4333f121aacaef3c7a44eded4b1c353fd48f4d9a0124a8e87adda056e897e5d), kept in Old/ as
 Thm_APFPaper6_pairs_of_ways_and_the_signed_weight_pre-restating_v189_2026-11-21.lean. No declaration is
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
source: Def_APFPaper6_PairsOfWays; Def_APFPaper6_TurnRule (pass 60). The author's "proceed" of 2026-11-19
 08:06 HST. The signed weight was found by machine in this pass and is proved here.
consumes_inputs: none.
statement: (named_headings_agree) the total with the headings named is the total of pass 60 at the
 heading's direction. (signed_pair_total) for any two starts, the pair total with each end signed plus
 for a heading along the rows and minus for one along the columns is: minus three to the t, times the
 sign of the start's heading, when the two starts are the same place and heading; nothing otherwise.
 (the_signed_weight_is_carried) the first case. (ways_from_two_starts_have_no_signed_pair_total) the
 second. (pair_total_the_other_way_round) the pair total of two starts taken the other way round is its
 mirror. (the_weight_has_no_second_part) so the pair total of a start with itself has no second part.
 (the_weight_after_one_two_and_three_records) with every end counted as one, from the start heading east:
 5, 25, 157. (two_starts_at_one_place_have_a_pair_total) with every end counted as one, the pair total of
 the start heading east and the start heading north at the same place is (2, -2) after one record: the
 plain count does not keep two starts apart, where the signed one does.
 (the_weight_is_not_carried_at_a_fixed_rate) so no whole number multiplies the weight at every record.
reading: the rule does not keep the weight, nor multiply it by a fixed number: five times five times five
 is 125 and the weight after three records is 157, because ways that meet add before they are squared.
 What it carries exactly, with two directions, is the weight of the ways that end heading along the rows
 less the weight of those that end heading along the columns.
not_claimed: that the pair total of a start with itself is a sum of squares over the ends (this seat's
 reading of the definition; no sum over places is typed); the spread of the weight, which is by machine
 only and has no closed form of the kind the totals have; that two ways meet on the ledger; that the
 weight is a chance of anything; that this is the ledger's rule; the speed of light.
-/
import Definitions.Def_APFPaper6_PairsOfWays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem named_headings_agree (t : ℕ) (f : ℤ × ℤ → ℤ) (a : ℤ × ℤ) (d : Dir4) :
    turnTotalD t f a d = turnTotal t f a (dirVec d) := by
  induction t generalizing a d with
  | zero => rfl
  | succ k ih =>
    have hm : ∀ z : ℤ, z + -1 = z - 1 := fun z => by ring
    cases d <;>
      · simp only [turnTotalD, turnTotal, sum3, moveDir, moveNum, stepTo, dirVec, ih, gmul,
          add_zero, sub_zero, neg_zero, neg_neg, sub_neg_eq_add, hm, Prod.mk.injEq]
        constructor <;> ring

theorem signed_pair_total (t : ℕ) (a b : ℤ × ℤ) (h g : Dir4) :
    pairTotal t (fun _ d => rowSign d) a b h g =
      if h = g ∧ a = b then ((-3) ^ t * rowSign h, 0) else (0, 0) := by
  induction t generalizing a b h g with
  | zero => simp [pairTotal]
  | succ k ih =>
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    cases h <;> cases g <;>
      · simp only [pairTotal, ih, sum3, moveDir, moveNum, stepTo, dirVec, gmul, gconj,
          reduceCtorEq, false_and, true_and, if_false, Prod.mk.injEq, add_left_inj]
        by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
          simp only [h1, h2, rowSign, and_self, and_true, and_false, if_true, if_false,
            Prod.mk.injEq] <;>
          (constructor <;> ring)


theorem the_signed_weight_is_carried (t : ℕ) (a : ℤ × ℤ) (h : Dir4) :
    pairTotal t (fun _ d => rowSign d) a a h h = ((-3) ^ t * rowSign h, 0) := by
  rw [signed_pair_total]; simp

theorem ways_from_two_starts_have_no_signed_pair_total (t : ℕ) (a b : ℤ × ℤ) (h g : Dir4)
    (hne : ¬(h = g ∧ a = b)) :
    pairTotal t (fun _ d => rowSign d) a b h g = (0, 0) := by
  rw [signed_pair_total, if_neg hne]

theorem pair_total_the_other_way_round (t : ℕ) (f : ℤ × ℤ → Dir4 → ℤ) (a b : ℤ × ℤ) (h g : Dir4) :
    pairTotal t f b a g h = gconj (pairTotal t f a b h g) := by
  induction t generalizing a b h g with
  | zero =>
    by_cases hc : h = g ∧ a = b
    · obtain ⟨rfl, rfl⟩ := hc
      simp [pairTotal, gconj]
    · have hc' : ¬(g = h ∧ b = a) := fun hx => hc ⟨hx.1.symm, hx.2.symm⟩
      simp [pairTotal, gconj, hc, hc']
  | succ k ih =>
    have e_ss := ih (stepTo a (moveDir Move.straight h)) (stepTo b (moveDir Move.straight g))
      (moveDir Move.straight h) (moveDir Move.straight g)
    have e_sl := ih (stepTo a (moveDir Move.left h)) (stepTo b (moveDir Move.straight g))
      (moveDir Move.left h) (moveDir Move.straight g)
    have e_sr := ih (stepTo a (moveDir Move.right h)) (stepTo b (moveDir Move.straight g))
      (moveDir Move.right h) (moveDir Move.straight g)
    have e_ls := ih (stepTo a (moveDir Move.straight h)) (stepTo b (moveDir Move.left g))
      (moveDir Move.straight h) (moveDir Move.left g)
    have e_ll := ih (stepTo a (moveDir Move.left h)) (stepTo b (moveDir Move.left g))
      (moveDir Move.left h) (moveDir Move.left g)
    have e_lr := ih (stepTo a (moveDir Move.right h)) (stepTo b (moveDir Move.left g))
      (moveDir Move.right h) (moveDir Move.left g)
    have e_rs := ih (stepTo a (moveDir Move.straight h)) (stepTo b (moveDir Move.right g))
      (moveDir Move.straight h) (moveDir Move.right g)
    have e_rl := ih (stepTo a (moveDir Move.left h)) (stepTo b (moveDir Move.right g))
      (moveDir Move.left h) (moveDir Move.right g)
    have e_rr := ih (stepTo a (moveDir Move.right h)) (stepTo b (moveDir Move.right g))
      (moveDir Move.right h) (moveDir Move.right g)
    simp only [pairTotal, sum3, e_ss, e_sl, e_sr, e_ls, e_ll, e_lr, e_rs, e_rl, e_rr, gmul, gconj, moveNum, Prod.mk.injEq]
    constructor <;> ring

theorem the_weight_has_no_second_part (t : ℕ) (f : ℤ × ℤ → Dir4 → ℤ) (a : ℤ × ℤ) (h : Dir4) :
    (pairTotal t f a a h h).2 = 0 := by
  have e := pair_total_the_other_way_round t f a a h h
  have e2 := congrArg Prod.snd e
  simp only [gconj] at e2
  linarith

theorem the_weight_after_one_two_and_three_records :
    pairTotal 1 (fun _ _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (5, 0) ∧
      pairTotal 2 (fun _ _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (25, 0) ∧
      pairTotal 3 (fun _ _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (157, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Two different starts at one place: after one record their plain pair total is not nothing. -/
theorem two_starts_at_one_place_have_a_pair_total :
    pairTotal 1 (fun _ _ => 1) (0, 0) (0, 0) Dir4.east Dir4.north = (2, -2) := by
  decide +kernel

theorem the_weight_is_not_carried_at_a_fixed_rate :
    ¬ ∃ c : ℤ, ∀ t : ℕ,
      (pairTotal (t + 1) (fun _ _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east).1 =
        c * (pairTotal t (fun _ _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east).1 := by
  rintro ⟨c, hc⟩
  obtain ⟨w1, w2, w3⟩ := the_weight_after_one_two_and_three_records
  have h0 := hc 0
  have h2 := hc 2
  rw [w1] at h0
  rw [w3, w2] at h2
  simp [pairTotal] at h0
  omega

end APFPaper6.TurnRule
