/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_stripe_law_with_three_directions
title: The stripe law with three directions: for two long-wave patterns, twice the square of the size of their pair number is the product of their weights and nine times the product of their flows; so waves along one line have the full pair number, waves at a right angle half its square, and waves head on none
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 5b83544f0ab0eae14d72db30796da6cfb96e1fc8f23d115c7b1101934e157f14), kept in Old/ as
 Thm_APFPaper6_the_stripe_law_with_three_directions_pre-restating_v189_2026-11-21.lean. No declaration is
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
source: Def_APFPaper6_LongWaves3. The author's "Prove it in lean" of 2026-11-19 10:06 HST and his ruling of
 09:56 HST (which ways meet). Thm_APFPaper6_the_stripe_law (this pass: the same with two directions). The
 patterns and the identities were found by machine and are proved here.
consumes_inputs: none.
statement: (waves3_are_top_patterns) the table of pass 61 multiplies wave3 a b c d by five.
 (a_top_pattern_in_the_planes_is_fixed_by_two_of_its_numbers, a_top_pattern_in_the_planes_is_a_wave3) a
 pattern whose numbers lie in the six planes reached from one start, and that the table multiplies by
 five, is fixed by its numbers at one heading and the heading against it, and doubled it is a wave3.
 (a_wave3_is_carried_along_its_direction) to the first order: the table and one, applied to the wave
 with each heading's number multiplied by its hop along the wave's direction, give the wave times twice
 the length of that direction. (weight_of_a_wave3, flow_of_a_wave3, the_direction3_has_a_whole_length,
 a_wave3_flows_at_a_third_of_its_weight) the weight is twelve times the sum of the four squares; the flow
 is four times the direction; the direction's length is the sum of the four squares; so the flow has a
 third of the size of the weight. (pair_number_of_two_waves3) the pair number has two parts and nothing
 in the last two. (the_stripe_law3) twice the sum of the squares of its two parts is the product of the
 two weights and nine times the product of the two flows. (weight_of_two_patterns3_laid_together) two
 patterns laid together with strengths s and t weigh s squared times the first weight, t squared times
 the second, and twice s t times the first part of the pair number.
 (a_quarter_of_the_swing_on_turns_the_pair_number3) the second wave taken a quarter of its swing on has
 the same weight and flow, and the pair number's two parts change places, one reversed.
 (head_on_waves3_have_no_pair_number, no_pair_number3_iff_the_flows_are_opposite,
 waves3_at_a_right_angle_have_half) the three cases. (place_number_of_a_wave3,
 the_place_number3_has_one_size_whatever_the_direction) if headings did not count, a wave would send to a
 place a number of one size whatever its direction. (a_ramp_of_a_wave3_is_carried,
 a_ramp3_lowered_is_the_ramp_moved_along_its_direction) one record of the rule takes the ramp of a wave
 to five times the ramp with its level lowered by six times the direction's length; lowering the level
 by eighteen times that length squared is moving the ramp by the direction itself. So the rule carries
 the ramp along its direction at a third of a hop a record, exactly.
reading: divide by the two weights. The size of the pair number over the weight, squared, is a half of
 one and the cosine of the angle between the two directions: the cosine of half the angle, squared.
not_claimed: anything for a wave of a set length; a pattern outside the six planes reached from one
 start; that what is counted where ways meet is the weight (not ruled); that a way's number has four
 whole parts; that this is the ledger's rule; that nature has been asked; the speed of light.
-/
import Definitions.Def_APFPaper6_LongWaves3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem waves3_are_top_patterns (a b c d : ℤ) :
    tableStep3 (wave3 a b c d) = h6scale 5 (wave3 a b c d) := by
  ext <;> simp only [tableStep3, plus5, qmul, wave3, h6scale, nscale] <;> ring

theorem a_wave3_is_carried_along_its_direction (a b c d : ℤ) :
    h6add (tableStep3 (headingTimes3 (waveDir3 a b c d) (wave3 a b c d)))
        (headingTimes3 (waveDir3 a b c d) (wave3 a b c d)) =
      h6scale (2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) (wave3 a b c d) := by
  ext <;>
    simp only [tableStep3, plus5, qmul, wave3, waveDir3, h6scale, nscale, h6add, nadd, headingTimes3] <;>
    ring

theorem weight_of_a_wave3 (a b c d : ℤ) :
    h6weight (wave3 a b c d) = 12 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  simp only [h6weight, weight, wave3]; ring

theorem flow_of_a_wave3 (a b c d : ℤ) :
    h6flow (wave3 a b c d) =
      ⟨4 * (waveDir3 a b c d).x, 4 * (waveDir3 a b c d).y, 4 * (waveDir3 a b c d).z⟩ := by
  ext <;> simp only [h6flow, weight, wave3, waveDir3] <;> ring

theorem the_direction3_has_a_whole_length (a b c d : ℤ) :
    dot (waveDir3 a b c d) (waveDir3 a b c d) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
  simp only [dot, waveDir3]; ring

theorem a_wave3_flows_at_a_third_of_its_weight (a b c d : ℤ) :
    9 * dot (h6flow (wave3 a b c d)) (h6flow (wave3 a b c d)) = h6weight (wave3 a b c d) ^ 2 := by
  rw [flow_of_a_wave3, weight_of_a_wave3]; simp only [dot, waveDir3]; ring

theorem pair_number_of_two_waves3 (a b c d e f g h : ℤ) :
    h6pair (wave3 a b c d) (wave3 e f g h) =
      ⟨12 * (a * e + b * f + c * g + d * h), 12 * (a * f - b * e + c * h - d * g), 0, 0⟩ := by
  ext <;> simp only [h6pair, nadd, qmul, qconj, wave3] <;> ring

/-- The stripe law with three directions. -/
theorem the_stripe_law3 (a b c d e f g h : ℤ) :
    2 * ((h6pair (wave3 a b c d) (wave3 e f g h)).r ^ 2 +
          (h6pair (wave3 a b c d) (wave3 e f g h)).x ^ 2) =
      h6weight (wave3 a b c d) * h6weight (wave3 e f g h) +
        9 * dot (h6flow (wave3 a b c d)) (h6flow (wave3 e f g h)) := by
  rw [pair_number_of_two_waves3, weight_of_a_wave3, weight_of_a_wave3, flow_of_a_wave3,
    flow_of_a_wave3]
  simp only [dot, waveDir3]; ring

theorem weight_of_two_patterns3_laid_together (s t : ℤ) (x y : Headings6) :
    h6weight (h6add (h6scale s x) (h6scale t y)) =
      s ^ 2 * h6weight x + t ^ 2 * h6weight y + 2 * s * t * (h6pair x y).r := by
  simp only [h6weight, weight, h6add, nadd, h6scale, nscale, h6pair, qmul, qconj]; ring

theorem a_quarter_of_the_swing_on_turns_the_pair_number3 (a b c d e f g h : ℤ) :
    h6pair (wave3 a b c d) (wave3 (-f) e (-h) g) =
        ⟨-(h6pair (wave3 a b c d) (wave3 e f g h)).x, (h6pair (wave3 a b c d) (wave3 e f g h)).r, 0, 0⟩ ∧
      h6weight (wave3 (-f) e (-h) g) = h6weight (wave3 e f g h) ∧
      h6flow (wave3 (-f) e (-h) g) = h6flow (wave3 e f g h) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pair_number_of_two_waves3, pair_number_of_two_waves3]; ext <;> simp only [] <;> ring
  · rw [weight_of_a_wave3, weight_of_a_wave3]; ring
  · rw [flow_of_a_wave3, flow_of_a_wave3]; ext <;> simp only [waveDir3] <;> ring

theorem head_on_waves3_have_no_pair_number (a b c d : ℤ) :
    h6flow (wave3 (-c) d a (-b)) =
        ⟨-(h6flow (wave3 a b c d)).x, -(h6flow (wave3 a b c d)).y, -(h6flow (wave3 a b c d)).z⟩ ∧
      h6pair (wave3 a b c d) (wave3 (-c) d a (-b)) = ⟨0, 0, 0, 0⟩ := by
  constructor
  · rw [flow_of_a_wave3, flow_of_a_wave3]; ext <;> simp only [waveDir3] <;> ring
  · rw [pair_number_of_two_waves3]; ext <;> simp only [] <;> ring

theorem no_pair_number3_iff_the_flows_are_opposite (a b c d e f g h : ℤ) :
    ((h6pair (wave3 a b c d) (wave3 e f g h)).r = 0 ∧
        (h6pair (wave3 a b c d) (wave3 e f g h)).x = 0) ↔
      9 * dot (h6flow (wave3 a b c d)) (h6flow (wave3 e f g h)) =
        -(h6weight (wave3 a b c d) * h6weight (wave3 e f g h)) := by
  have hl := the_stripe_law3 a b c d e f g h
  constructor
  · rintro ⟨h0, h1⟩; rw [h0, h1] at hl; linarith
  · intro h1
    have h2 : (h6pair (wave3 a b c d) (wave3 e f g h)).r ^ 2 +
        (h6pair (wave3 a b c d) (wave3 e f g h)).x ^ 2 = 0 := by linarith
    have hr := sq_nonneg (h6pair (wave3 a b c d) (wave3 e f g h)).r
    have hx := sq_nonneg (h6pair (wave3 a b c d) (wave3 e f g h)).x
    have hr0 : (h6pair (wave3 a b c d) (wave3 e f g h)).r ^ 2 = 0 := by linarith
    have hx0 : (h6pair (wave3 a b c d) (wave3 e f g h)).x ^ 2 = 0 := by linarith
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp hr0, pow_eq_zero_iff (two_ne_zero) |>.mp hx0⟩

theorem waves3_at_a_right_angle_have_half (a b c d e f g h : ℤ)
    (hperp : dot (h6flow (wave3 a b c d)) (h6flow (wave3 e f g h)) = 0) :
    2 * ((h6pair (wave3 a b c d) (wave3 e f g h)).r ^ 2 +
          (h6pair (wave3 a b c d) (wave3 e f g h)).x ^ 2) =
      h6weight (wave3 a b c d) * h6weight (wave3 e f g h) := by
  have hl := the_stripe_law3 a b c d e f g h
  rw [hperp] at hl; linarith

theorem place_number_of_a_wave3 (a b c d : ℤ) :
    h6sum (wave3 a b c d) = ⟨6 * a, 6 * b, 6 * c, -(6 * d)⟩ := by
  ext <;> simp only [h6sum, nadd, wave3] <;> ring

theorem the_place_number3_has_one_size_whatever_the_direction (a b c d : ℤ) :
    weight (h6sum (wave3 a b c d)) = 3 * h6weight (wave3 a b c d) := by
  rw [place_number_of_a_wave3, weight_of_a_wave3]; simp only [weight]; ring

theorem a_ramp_of_a_wave3_is_carried (a b c d β : ℤ) (x : V3) :
    fieldStep3 (ramp3 a b c d β) x =
      h6scale 5 (ramp3 a b c d (β - 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) x) := by
  ext <;>
    simp only [fieldStep3, ramp3, tableStep3, plus5, qmul, wave3, waveDir3, dot, h6scale, nscale,
      h6add, nadd, headingTimes3] <;>
    ring

theorem a_ramp3_lowered_is_the_ramp_moved_along_its_direction (a b c d β : ℤ) (x : V3) :
    ramp3 a b c d (β - 18 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) x =
      ramp3 a b c d β
        ⟨x.x - (waveDir3 a b c d).x, x.y - (waveDir3 a b c d).y, x.z - (waveDir3 a b c d).z⟩ := by
  ext <;>
    simp only [ramp3, wave3, waveDir3, dot, h6scale, nscale, h6add, nadd, headingTimes3] <;> ring

theorem a_top_pattern_in_the_planes_is_fixed_by_two_of_its_numbers (x : Headings6)
    (h1 : x.px.y = 0) (h2 : x.px.z = 0) (h3 : x.mx.r = 0) (h4 : x.mx.x = 0)
    (h5 : x.py.y = x.py.x) (h6 : x.py.z = x.py.r) (h7 : x.my.y = -x.my.x) (h8 : x.my.z = -x.my.r)
    (h9 : x.pz.y = -x.pz.r) (h10 : x.pz.z = x.pz.x) (h11 : x.mz.y = x.mz.r) (h12 : x.mz.z = -x.mz.x)
    (htop : tableStep3 x = h6scale 5 x) :
    (2 * x.py.r = x.px.r + x.mx.z ∧ 2 * x.py.x = x.px.x + x.mx.y) ∧
      (2 * x.my.r = x.px.r - x.mx.z ∧ 2 * x.my.x = x.px.x - x.mx.y) ∧
      (2 * x.pz.r = x.px.r - x.mx.y ∧ 2 * x.pz.x = x.px.x + x.mx.z) ∧
      (2 * x.mz.r = x.px.r + x.mx.y ∧ 2 * x.mz.x = x.px.x - x.mx.z) := by
  have e1 := congrArg (fun q => q.px.r) htop
  have e2 := congrArg (fun q => q.px.x) htop
  have e3 := congrArg (fun q => q.mx.y) htop
  have e4 := congrArg (fun q => q.mx.z) htop
  have e5 := congrArg (fun q => q.py.r) htop
  have e6 := congrArg (fun q => q.py.x) htop
  have e7 := congrArg (fun q => q.my.r) htop
  have e8 := congrArg (fun q => q.my.x) htop
  have e9 := congrArg (fun q => q.pz.r) htop
  have e10 := congrArg (fun q => q.pz.x) htop
  have e11 := congrArg (fun q => q.mz.r) htop
  have e12 := congrArg (fun q => q.mz.x) htop
  simp only [tableStep3, plus5, qmul, h6scale, nscale] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem a_top_pattern_in_the_planes_is_a_wave3 (x : Headings6)
    (h1 : x.px.y = 0) (h2 : x.px.z = 0) (h3 : x.mx.r = 0) (h4 : x.mx.x = 0)
    (h5 : x.py.y = x.py.x) (h6 : x.py.z = x.py.r) (h7 : x.my.y = -x.my.x) (h8 : x.my.z = -x.my.r)
    (h9 : x.pz.y = -x.pz.r) (h10 : x.pz.z = x.pz.x) (h11 : x.mz.y = x.mz.r) (h12 : x.mz.z = -x.mz.x)
    (htop : tableStep3 x = h6scale 5 x) :
    h6scale 2 x = wave3 x.px.r x.px.x x.mx.y (-x.mx.z) := by
  obtain ⟨⟨f1, f2⟩, ⟨f3, f4⟩, ⟨f5, f6⟩, ⟨f7, f8⟩⟩ :=
    a_top_pattern_in_the_planes_is_fixed_by_two_of_its_numbers x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 htop
  ext <;> simp only [h6scale, nscale, wave3] <;> linarith

end APFPaper6.TurnRule3
