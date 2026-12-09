/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_family_of_rules_that_keep_the_weight
title: With three directions, a rule with straight on times s, a corner onto the next axis r1 times its eighth turn and a corner onto the axis before r2 times it keeps the weight exactly when s times (r1 and r2) and twice r1 r2 total nothing; the rules of passes 67 and 69 are the two ends
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 7dbf2bc3010b308eb5d50065a6ca893ca44a5f321ad68c11d67c5d22eec94f74), kept in Old/ as
 Thm_APFPaper6_a_family_of_rules_that_keep_the_weight_pre-restating_v189_2026-11-21.lean. No declaration is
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 10 modules of the two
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
source: Def_APFPaper6_AxisOrderFamily; Thm_APFPaper6_the_rule_that_keeps_the_weight_with_three_directions
 (pass 67), whose helper theorems are used. The author's "look at this more carefully" of 2026-11-19
 12:06 HST. The family was found by hand in this pass and checked by machine before typing.
consumes_inputs: none.
statement: (the_family_table_times_its_mirror, with one staged theorem for each first heading) if
 s (r1 + r2) + 2 r1 r2 = 0 then the table times its mirror is s squared and four r1 squared and four r2
 squared on the diagonal, and nothing off it. (the_family_keeps_the_weight_only_so) if the table times
 its mirror has that form then s (r1 + r2) + 2 r1 r2 = 0. (one_record_of_the_family,
 the_family_keeps_the_pair_total) under that condition the pair total with one at every end is that
 whole number to the t for one start and nothing for two different starts, for every t.
 (the_two_rules_are_the_ends_of_the_family) with s one and both corners minus one the numbers are those
 of the kept rule of pass 67; with no straight on, the next axis one and the axis before nothing, they
 are those of pass 69. (a_rule_between_the_two_keeps_the_weight) with s three, the next axis three and
 the axis before minus one, the weight from one start is forty-nine to the t.
reading: going straight on is not what divides the rule of pass 67 from the rule of pass 69. There is a
 line of weight-keeping rules between them, all but one end with straight on. What sets the rule of
 pass 67 apart is that it treats the axis next and the axis before alike, which is what a quarter turn
 of the grid exchanges.
not_claimed: that any of these rules is adopted; anything about their waves, rates or errors (by machine
 only); that every weight-keeping rule on six headings is in this family (corners may carry other
 numbers than a whole multiple of the eighth turn; not looked at); that a rule the same after every
 turn of the grid must have the four patterns of pass 69 (by machine and by hand, not typed).
-/
import Definitions.Def_APFPaper6_AxisOrderFamily
import Theorems.Thm_APFPaper6_the_rule_that_keeps_the_weight_with_three_directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_family_table_times_its_mirror_from_px (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.px d)) (cornerNumF s r1 r2 g d)) =
      if Heading.px = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_mx (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.mx d)) (cornerNumF s r1 r2 g d)) =
      if Heading.mx = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_py (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.py d)) (cornerNumF s r1 r2 g d)) =
      if Heading.py = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_my (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.my d)) (cornerNumF s r1 r2 g d)) =
      if Heading.my = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_pz (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.pz d)) (cornerNumF s r1 r2 g d)) =
      if Heading.pz = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror_from_mz (s r1 r2 : ℤ)
    (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 Heading.mz d)) (cornerNumF s r1 r2 g d)) =
      if Heading.mz = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases g <;> apply num4_part_by_part <;>
    simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] <;>
    first | linear_combination hc | linear_combination -hc | linear_combination 2 * hc | linear_combination -2 * hc | linear_combination (0 : ℤ) * hc

theorem the_family_table_times_its_mirror (s r1 r2 : ℤ) (hc : s * (r1 + r2) + 2 * r1 * r2 = 0)
    (h g : Heading) :
    sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 h d)) (cornerNumF s r1 r2 g d)) =
      if h = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  cases h
  · exact the_family_table_times_its_mirror_from_px s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_mx s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_py s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_my s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_pz s r1 r2 hc g
  · exact the_family_table_times_its_mirror_from_mz s r1 r2 hc g

theorem the_family_keeps_the_weight_only_so (s r1 r2 : ℤ)
    (hk : ∀ h g : Heading, sum6 (fun d => qmul (qconj (cornerNumF s r1 r2 h d)) (cornerNumF s r1 r2 g d)) =
      if h = g then ⟨s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩) :
    s * (r1 + r2) + 2 * r1 * r2 = 0 := by
  have e := congrArg Num4.r (hk Heading.px Heading.py)
  simp [sum6, cornerNumF, axisOf, headVec, cross, along, qmul, qconj] at e
  linarith [e]

theorem one_record_of_the_family (s r1 r2 : ℤ) (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (c : ℤ)
    (a b : V3) (h g : Heading) :
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumF s r1 r2 h m))
        (if m = n ∧ stepTo3 a m = stepTo3 b n then ⟨c, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩))
        (cornerNumF s r1 r2 g n))) =
      if h = g ∧ a = b then ⟨(s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) * c, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  simp only [a_plain_number_between]
  have hA := the_family_table_times_its_mirror s r1 r2 hc h g
  have hr := congrArg Num4.r hA
  have hx := congrArg Num4.x hA
  have hy := congrArg Num4.y hA
  have hz := congrArg Num4.z hA
  simp only [sum6] at hr hx hy hz
  by_cases hab : a = b
  · subst hab
    by_cases hg : h = g
    · subst hg
      simp only [if_true] at hr hx hy hz
      apply num4_part_by_part
      · simp [sum6]; linear_combination c * hr
      · simp [sum6]; linear_combination c * hx
      · simp [sum6]; linear_combination c * hy
      · simp [sum6]; linear_combination c * hz
    · simp only [if_neg hg] at hr hx hy hz
      apply num4_part_by_part
      · simp [sum6, hg]; linear_combination c * hr
      · simp [sum6, hg]; linear_combination c * hx
      · simp [sum6, hg]; linear_combination c * hy
      · simp [sum6, hg]; linear_combination c * hz
  · simp [sum6, stepTo3_same_heading, hab]

theorem the_family_keeps_the_pair_total (s r1 r2 : ℤ) (hc : s * (r1 + r2) + 2 * r1 * r2 = 0) (t : ℕ) :
    ∀ (a b : V3) (h g : Heading),
      pairTotal3F s r1 r2 t (fun _ _ => 1) a b h g =
        if h = g ∧ a = b then ⟨(s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) ^ t, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  induction t with
  | zero => intro a b h g; simp [pairTotal3F]
  | succ t ih =>
    intro a b h g
    simp only [pairTotal3F, ih]
    rw [one_record_of_the_family s r1 r2 hc]
    have e : (s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) ^ (t + 1) =
        (s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) * (s ^ 2 + 4 * r1 ^ 2 + 4 * r2 ^ 2) ^ t := by ring
    rw [e]

theorem the_two_rules_are_the_ends_of_the_family (h b : Heading) :
    cornerNumF 1 (-1) (-1) h b = cornerNumK h b ∧ cornerNumF 0 1 0 h b = cornerNumN h b := by
  cases h <;> cases b <;> decide +kernel

theorem a_rule_between_the_two_keeps_the_weight (t : ℕ) (a : V3) (h : Heading) :
    pairTotal3F 3 3 (-1) t (fun _ _ => 1) a a h h = ⟨(49 : ℤ) ^ t, 0, 0, 0⟩ := by
  rw [the_family_keeps_the_pair_total 3 3 (-1) (by norm_num)]; simp

end APFPaper6.TurnRule3
