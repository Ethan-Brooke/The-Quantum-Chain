/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_rule_that_keeps_the_weight
title: With two directions, the turn rule with the right corner reversed keeps the weight and every pair number at five a record for every number of records, and the choices of signs on the corners that do so are exactly that rule relabelled
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 c9aa6ab3b8c62e45d4fc4104174a98afecc8648085aa1c78a0f7788ae2c5444f), kept in Old/ as
 Thm_APFPaper6_the_rule_that_keeps_the_weight_pre-restating_v189_2026-11-21.lean. No declaration is changed.
 THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 4 modules of the two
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
source: Def_APFPaper6_TheKeptRule; Def_APFPaper6_PairsOfWays (pass 63); Def_APFPaper6_LongWaves (pass 65,
 the weight and the pair number of a pattern). The author's ruling of 2026-11-19 11:32 HST
 (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19). The search of every choice of signs
 was first done by machine (NOTE_what_was_missed_the_signs_of_the_corners_and_going_back_2026-11-19).
consumes_inputs: none.
statement: (the_pair_total_is_kept) for every number of records t and any two starts, the pair total with
 one at every end is five to the t if the two starts are the same place and heading, and nothing if they
 are not. (the_weight_is_five_to_the_t) so the weight from any one start is five to the t.
 (two_starts_never_get_a_pair_number) and two different starts have no pair total, at every t.
 (the_kept_table_keeps_every_pair_number, the_kept_table_keeps_the_weight) one record of the rule on any
 two patterns at a place multiplies their pair number by five, and the weight of any pattern by five.
 (a_left_then_a_right_is_the_reverse) a left corner then a right one multiplies by (-2, 0).
 (four_corners_round_are_still_the_reverse) four left corners, and four right, multiply by (-4, 0).
 (turning_back_still_cancels) two left corners and two right corners total nothing.
 (the_smallest_case) "left, right, left" carries (-2, -2) and "straight, left, straight" carries (1, 1);
 together (-1, -1). (the_kept_signs) with no sign on the left corners and one on every right corner, the
 table times its mirror is five on the diagonal and nothing off it. (the_filed_signs_do_not_keep) with no
 sign on any corner, as first filed, it is not. (the_signs_that_keep_the_weight) for any choice of the
 eight signs, the table times its mirror is five on the diagonal and nothing off it exactly when the
 choice is the kept one relabelled: there is a sign for each heading, the sign on a left corner is the
 product of the signs of its two headings, and the sign on a right corner is that product reversed.
reading: the author's rulings fix a corner's number up to its sign. Asking that the rule read backwards
 undo the rule, which is that the table times its mirror is a multiple of the identity, fixes the signs
 up to relabelling: a left then a right counts as the reverse. Then the weight is carried at exactly five
 a record and two different starts never come to have a pair number.
not_claimed: that the weight where ways meet is this pair total (this seat's reading, as in pass 63); that
 a way carries a number that multiplies along the way and adds where ways meet (supplied); that one
 record of the rule is a process that keeps no record (the author's ruling of 11:32 HST, not derived);
 anything about the rate, the waves or the stripes under this rule (not typed here); anything with three
 directions (the next file).
-/
import Definitions.Def_APFPaper6_TheKeptRule
import Definitions.Def_APFPaper6_LongWaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem stepTo_same_heading (a b : ℤ × ℤ) (d : Dir4) : stepTo a d = stepTo b d ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [stepTo] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · intro h; rw [h]

theorem the_pair_total_is_kept (t : ℕ) : ∀ (a b : ℤ × ℤ) (h g : Dir4),
    pairTotalK t (fun _ _ => 1) a b h g = if h = g ∧ a = b then ((5 : ℤ) ^ t, 0) else (0, 0) := by
  induction t with
  | zero => intro a b h g; simp [pairTotalK]
  | succ t ih =>
    intro a b h g
    simp only [pairTotalK, ih]
    by_cases hab : a = b
    · subst hab
      cases h <;> cases g <;>
        simp [sum3, moveDir, moveNumK, gmul, gconj, pow_succ] <;> ring
    · cases h <;> cases g <;>
        simp [sum3, moveDir, moveNumK, gmul, gconj, stepTo_same_heading, hab]

theorem the_weight_is_five_to_the_t (t : ℕ) (a : ℤ × ℤ) (h : Dir4) :
    pairTotalK t (fun _ _ => 1) a a h h = ((5 : ℤ) ^ t, 0) := by
  rw [the_pair_total_is_kept]; simp

theorem two_starts_never_get_a_pair_number (t : ℕ) (a b : ℤ × ℤ) (h g : Dir4)
    (hne : ¬(h = g ∧ a = b)) :
    pairTotalK t (fun _ _ => 1) a b h g = (0, 0) := by
  rw [the_pair_total_is_kept, if_neg hne]

theorem the_kept_table_keeps_every_pair_number (x y : Headings) :
    hpair (tableStepK x) (tableStepK y) = (5 * (hpair x y).1, 5 * (hpair x y).2) := by
  simp only [hpair, tableStepK, gmul, gconj]
  apply Prod.ext <;> dsimp only <;> ring

theorem the_kept_table_keeps_the_weight (x : Headings) :
    hweight (tableStepK x) = 5 * hweight x := by
  simp only [hweight, tableStepK, gmul]
  ring

theorem a_left_then_a_right_is_the_reverse (z : ℤ × ℤ) :
    gmul (moveNumK Move.right) (gmul (moveNumK Move.left) z) = (-2 * z.1, -2 * z.2) := by
  simp only [moveNumK, gmul]
  apply Prod.ext <;> dsimp only <;> ring

theorem four_corners_round_are_still_the_reverse (z : ℤ × ℤ) :
    gmul (moveNumK Move.left) (gmul (moveNumK Move.left) (gmul (moveNumK Move.left)
        (gmul (moveNumK Move.left) z))) = (-4 * z.1, -4 * z.2) ∧
      gmul (moveNumK Move.right) (gmul (moveNumK Move.right) (gmul (moveNumK Move.right)
        (gmul (moveNumK Move.right) z))) = (-4 * z.1, -4 * z.2) := by
  simp only [moveNumK, gmul]
  constructor <;> apply Prod.ext <;> dsimp only <;> ring

theorem turning_back_still_cancels (z : ℤ × ℤ) :
    ((gmul (moveNumK Move.left) (gmul (moveNumK Move.left) z)).1 +
        (gmul (moveNumK Move.right) (gmul (moveNumK Move.right) z)).1,
      (gmul (moveNumK Move.left) (gmul (moveNumK Move.left) z)).2 +
        (gmul (moveNumK Move.right) (gmul (moveNumK Move.right) z)).2) = (0, 0) := by
  simp only [moveNumK, gmul]
  apply Prod.ext <;> dsimp only <;> ring

theorem the_smallest_case :
    gmul (moveNumK Move.left) (gmul (moveNumK Move.right) (moveNumK Move.left)) = (-2, -2) ∧
      gmul (moveNumK Move.straight) (gmul (moveNumK Move.left) (moveNumK Move.straight)) = (1, 1) ∧
      ((-2 : ℤ) + 1, (-2 : ℤ) + 1) = ((-1 : ℤ), (-1 : ℤ)) := by
  decide

theorem the_kept_signs (h g : Dir4) :
    gramS (fun _ => false) (fun _ => true) h g = if h = g then (5, 0) else (0, 0) := by
  cases h <;> cases g <;> decide

theorem the_filed_signs_do_not_keep :
    gramS (fun _ => false) (fun _ => false) Dir4.east Dir4.north ≠ (0, 0) := by
  decide

theorem the_signs_that_keep_the_weight (l0 l1 l2 l3 r0 r1 r2 r3 : Bool) :
    (∀ h g : Dir4, gramS (ofFour l0 l1 l2 l3) (ofFour r0 r1 r2 r3) h g =
        if h = g then (5, 0) else (0, 0)) ↔
      ∃ k0 k1 k2 k3 : Bool,
        l0 = xor k0 k1 ∧ l1 = xor k1 k2 ∧ l2 = xor k2 k3 ∧ l3 = xor k3 k0 ∧
        r0 = !(xor k0 k3) ∧ r1 = !(xor k1 k0) ∧ r2 = !(xor k2 k1) ∧ r3 = !(xor k3 k2) := by
  constructor
  · intro hk
    have e1 := hk Dir4.east Dir4.north
    have e2 := hk Dir4.north Dir4.west
    have e3 := hk Dir4.west Dir4.south
    have e4 := hk Dir4.south Dir4.east
    have e5 := hk Dir4.east Dir4.west
    refine ⟨false, l0, xor l0 l1, xor (xor l0 l1) l2, ?_⟩
    revert e1 e2 e3 e4 e5
    cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;> cases r0 <;> cases r1 <;> cases r2 <;>
      cases r3 <;> decide
  · rintro ⟨k0, k1, k2, k3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h g
    cases k0 <;> cases k1 <;> cases k2 <;> cases k3 <;> cases h <;> cases g <;> decide

end APFPaper6.TurnRule
