/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_at_even_links_no_word_tells_a_ways_number_from_its_mirror_at_a_place_and_with_one_link_of_count_one_four_contexts_tell_it_apart_up_to_a_complex_multiple
title: Importing clause 7 (a) into the one world. At even links every word of one way's ticks, makings and common quarter turns carries the mirror of a field to the mirror of its result, so no such word, read by a making at the origin, tells a way's number from its mirror; the two numbers with both parts one, the second with the part against turned over, are mirrors and not complex multiples, while the world of two ways at a place tells the matching joints apart. With one link of count one, six ticks tell them apart, and four completed contexts at the origin tell a way's numbers apart exactly up to a complex multiple
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 11:06 Pacific: "can we import the new stuff to the one world? why
 have two... lets build a single one that holds all the rules". This seat's script outside Lean, which found the
 mirror at even links and the four contexts with the link; only what is typed here is claimed.
 Def_APFOne_TheMirrorOfAWaysFieldAndOneWaysWordsAtAPlaceWithAndWithoutALink. Sib's clause 7 (a) at a place.
 Pass 238 (witnessLinks) and pass 242 (makeAt, the axes ahead and behind).
status: Every statement is about one way's field in the SUPPLIED one world and quarter-turn one world, at the
 origin, and about the supplied world of two ways at a place. Nothing is derived from the inputs. The joint, the
 second way's steps and the tie's makings are not typed here.
statement: in words.
 1. The relay of a mirrored number is the conjugate of the relay.
 2. Two quarter turns more is the sign.
 3. A step behind along any axis takes one from the sum of the coordinates; a step ahead adds one.
 4. A tick is the relay from behind with the axis and from ahead against it.
 5. A tick of a mirrored field is the mirror, one quarter turn fewer, of the tick.
 6. A making at a place of a mirrored field is the mirror of the making; so is nought.
 7. The common quarter turn of a mirrored field is the mirror, two quarter turns more, of the common quarter
    turn.
 8. So any list of one way's steps carries the mirror of a field to the mirror of its result, turned by the
    list's count.
 9. A number held at the origin alone, mirrored, is the mirror of that field; and the mirror keeps the weight.
 10. So at even links no list of steps, read by a making at the origin, tells a number from its mirror.
 11. With one link of count one on the step from the origin along the second axis, six ticks act at the origin
     by fluxNum.
 12. The number with both parts one and the number with the part against turned over are mirrors, and they
     are not complex multiples of each other.
 13. So at even links no word of one way at a place tells them apart; with the link, six ticks and the making
     with the axis leave nought of the first and thirty-two of the second.
 14. In the world of two ways at a place, some completed context tells the matching joints apart.
 15. With the link, the word with a making partway acts at the origin by fluxPartNum; the four record weights
     at the origin are written out.
 16. Two complex numbers whose sizes and product of conjugate and other scale alike are a complex multiple.
 17. So with the link, two numbers of weight not nought with the same four record shares are complex
     multiples of each other.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here says a weight or a share
 is a probability.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFOne_TheMirrorOfAWaysFieldAndOneWaysWordsAtAPlaceWithAndWithoutALink
import Theorems.Thm_APFOne_under_call_35_K2s_clauses_4_6_8_10_and_12_at_a_place_of_the_one_world_and_the_word_with_a_making_partway_is_a_making_read_through_one_turn
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_every_turn_keeps_the_weight_each_tick_doubles_it_and_each_test_shares_it_out_so_the_forced_score_does_the_same

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.Mirror

theorem relay_mirrorNum (q : Num4) : APFPaper6.MarkWorld.relay (mirrorNum q) = conjNum (APFPaper6.MarkWorld.relay q) := by
  simp only [APFPaper6.MarkWorld.relay, mirrorNum, conjNum]; ext <;> simp <;> ring

theorem iPow_two_add (m : ZMod 4) (q : Num4) : iPow (m + 2) q = ⟨-(iPow m q).r, -(iPow m q).x, -(iPow m q).y, -(iPow m q).z⟩ := by
  rw [add_comm, iPow_add, two_quarter_turns_are_the_sign]

theorem coord_behind (k : Fin 3) (p : V3) :
    (((behind k p).x + (behind k p).y + (behind k p).z : ℤ) : ZMod 4) = ((p.x + p.y + p.z : ℤ) : ZMod 4) - 1 := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> simp [behind] <;> ring

theorem coord_ahead (k : Fin 3) (p : V3) :
    (((ahead k p).x + (ahead k p).y + (ahead k p).z : ℤ) : ZMod 4) = ((p.x + p.y + p.z : ℤ) : ZMod 4) + 1 := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> simp [ahead] <;> ring

theorem tickField_eq_trueFrom (k : Fin 3) (φ : V3 → Num4) (p : V3) :
    tickField k φ p = trueFrom (APFPaper6.MarkWorld.relay (φ (behind k p))) (APFPaper6.MarkWorld.relay (φ (ahead k p))) := rfl

theorem tick_mirror (k : Fin 3) (n : ZMod 4) (ψ : V3 → Num4) :
    tickField k (mirror n ψ) = mirror (n - 1) (tickField k ψ) := by
  funext p
  rw [tickField_eq_trueFrom]
  simp only [mirror, coord_behind, coord_ahead, relay_iPow, relay_mirrorNum]
  have e1 : n + (((p.x + p.y + p.z : ℤ) : ZMod 4) - 1) = n - 1 + ((p.x + p.y + p.z : ℤ) : ZMod 4) := by ring
  have e2 : n + (((p.x + p.y + p.z : ℤ) : ZMod 4) + 1) = (n - 1 + ((p.x + p.y + p.z : ℤ) : ZMod 4)) + 2 := by ring
  rw [e1, e2, iPow_add _ 2, ← iPow_trueFrom, tickField_eq_trueFrom]
  congr 1
  rw [two_quarter_turns_are_the_sign]
  simp only [trueFrom, conjNum, mirrorNum, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem mirrorNum_zero : mirrorNum ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by simp [mirrorNum]

theorem partOn_iPow_mirrorNum (s : Bool) (m : ZMod 4) (q : Num4) :
    APFPaper6.MarkWorld.partOn s (iPow m (mirrorNum q)) = iPow m (mirrorNum (APFPaper6.MarkWorld.partOn s q)) := by
  rw [← iPow_partOn]
  congr 1
  cases s <;> simp [APFPaper6.MarkWorld.partOn, mirrorNum]

theorem make_mirror (q : V3) (s : Bool) (n : ZMod 4) (ψ : V3 → Num4) :
    APFOne.AtAPlace.makeAt q s (mirror n ψ) = mirror n (APFOne.AtAPlace.makeAt q s ψ) := by
  funext p
  by_cases h : p = q
  · subst h
    simp only [APFOne.AtAPlace.makeAt, mirror, onlyAt, if_true, partOn_iPow_mirrorNum]
  · simp only [APFOne.AtAPlace.makeAt, mirror, onlyAt, h, if_false, mirrorNum_zero, iPow_zero_num]

theorem mirrorNum_iTurn (q : Num4) : mirrorNum (iTurn q) = iPow 3 (mirrorNum q) := by
  show mirrorNum (iTurn q) = iTurn (iTurn (iTurn (mirrorNum q)))
  simp only [iTurn_apply, mirrorNum]
  ext <;> simp

theorem knock_mirror (n : ZMod 4) (ψ : V3 → Num4) :
    (fun p => iTurn (mirror n ψ p)) = mirror (n + 2) (fun p => iTurn (ψ p)) := by
  funext p
  simp only [mirror, mirrorNum_iTurn]
  rw [← iPow_add]
  show iPow 1 (iPow _ _) = _
  rw [← iPow_add]
  congr 1
  ring_nf
  rw [show (5 : ZMod 4) = 1 from rfl]

theorem run_mirror (l : List OneStep) : ∀ (n : ZMod 4) (ψ : V3 → Num4),
    runOne l (mirror n ψ) = mirror (n + shiftOf l) (runOne l ψ) := by
  induction l with
  | nil => intro n ψ; simp [runOne, shiftOf]
  | cons st l ih =>
    intro n ψ
    cases st with
    | tick k =>
      simp only [runOne, shiftOf, tick_mirror, ih]
      congr 1
      ring
    | make q s =>
      simp only [runOne, shiftOf, make_mirror, ih]
    | knock =>
      simp only [runOne, shiftOf, knock_mirror, ih]
      congr 1
      ring

theorem onlyAt_origin_mirror (v : Num4) :
    onlyAt ⟨0, 0, 0⟩ (mirrorNum v) = mirror 0 (onlyAt ⟨0, 0, 0⟩ v) := by
  funext p
  by_cases h : p = ⟨0, 0, 0⟩
  · subst h; simp [mirror, onlyAt]; rfl
  · simp [mirror, onlyAt, h, mirrorNum_zero, iPow_zero_num]

theorem weight_mirrorNum (q : Num4) : weight (mirrorNum q) = weight q := by
  simp [weight, mirrorNum]

theorem at_even_links_no_word_of_ticks_and_makings_tells_a_number_from_its_mirror_at_the_origin
    (l : List OneStep) (s : Bool) (v : Num4) : recordWeight l s (mirrorNum v) = recordWeight l s v := by
  unfold recordWeight
  rw [onlyAt_origin_mirror, run_mirror]
  simp only [mirror]
  rw [partOn_iPow_mirrorNum, APFOne.Quarter.iPow_keeps_the_weight, weight_mirrorNum]

theorem iPow_one_eq (q : Num4) : iPow 1 q = iTurn q := rfl

theorem with_one_link_of_count_one_six_ticks_act_at_the_origin_by_fluxNum (v : Num4) :
    sixTicksThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ = fluxNum v := by
  simp only [sixTicksThrough, tickThrough, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, iPow_one_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, fluxNum]
  ext <;> simp <;> ring

theorem the_two_numbers_are_mirrors : mirrorNum ⟨1, 0, 1, 0⟩ = ⟨1, 0, -1, 0⟩ := by simp [mirrorNum]

theorem the_two_numbers_are_not_complex_multiples :
    ¬ ∃ κ : ℂ, APFSib.Place.cpart ⟨1, 0, -1, 0⟩ = κ • APFSib.Place.cpart ⟨1, 0, 1, 0⟩ := by
  rintro ⟨κ, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [APFSib.Place.cpart, Complex.ext_iff] at h0 h1
  obtain ⟨hr, hi⟩ := h0
  obtain ⟨hr1, _⟩ := h1
  linarith [hr, hr1]

theorem at_even_links_the_one_world_does_not_tell_the_two_numbers_apart_at_a_place
    (l : List OneStep) (s : Bool) : recordWeight l s ⟨1, 0, 1, 0⟩ = recordWeight l s ⟨1, 0, -1, 0⟩ := by
  rw [← the_two_numbers_are_mirrors, at_even_links_no_word_of_ticks_and_makings_tells_a_number_from_its_mirror_at_the_origin]

theorem with_one_link_of_count_one_six_ticks_and_a_making_tell_them_apart :
    weight (APFPaper6.MarkWorld.partOn true
        (sixTicksThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩) ⟨0, 0, 0⟩)) = 0 ∧
      weight (APFPaper6.MarkWorld.partOn true
        (sixTicksThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩) ⟨0, 0, 0⟩)) = 32 := by
  rw [with_one_link_of_count_one_six_ticks_act_at_the_origin_by_fluxNum,
    with_one_link_of_count_one_six_ticks_act_at_the_origin_by_fluxNum]
  simp [fluxNum, APFPaper6.MarkWorld.partOn, weight]

theorem in_the_ancestor_world_a_completed_context_tells_the_matching_joints_apart :
    ∃ i j, APFSib.Place.recShare (APFSib.Place.toC (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩)) i j ≠
      APFSib.Place.recShare (APFSib.Place.toC (⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩)) i j := by
  by_contra hall
  simp only [not_exists, ne_eq, not_not] at hall
  have h := (APFSib.Place.record_shares_tell_held_joints_apart_exactly_up_to_a_complex_multiple
    (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) (⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩) (by decide) (by decide)).1 hall
  obtain ⟨κ, hκ⟩ := h
  have h0 := congrFun hκ (0, 0)
  have h1 := congrFun hκ (1, 0)
  simp [APFSib.Place.toC, APFSib.Place.cpart, Complex.ext_iff] at h0 h1
  linarith [h0.1, h1.1]

theorem with_one_link_of_count_one_the_word_with_a_making_partway_acts_at_the_origin_by_fluxPartNum (v : Num4) :
    partwayThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ = fluxPartNum v := by
  simp only [partwayThrough, APFOne.AtAPlace.makeAt, tickThrough, APFOne.Quarter.witnessLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq, APFPaper6.MarkWorld.partOn]
  norm_num
  simp only [iPow_zero, iPow_one_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, fluxPartNum]
  ext <;> simp <;> ring

theorem the_four_weights (v : Num4) :
    fourWeights v 0 = v.r ^ 2 + v.x ^ 2 ∧ fourWeights v 1 = v.y ^ 2 + v.z ^ 2 ∧
      fourWeights v 2 = 8 * ((v.r - v.y) ^ 2 + (v.x - v.z) ^ 2) ∧
      fourWeights v 3 = 4 * ((v.r - v.z) ^ 2 + (v.x + v.y) ^ 2) := by
  simp only [fourWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    with_one_link_of_count_one_six_ticks_act_at_the_origin_by_fluxNum,
    with_one_link_of_count_one_the_word_with_a_making_partway_acts_at_the_origin_by_fluxPartNum]
  refine ⟨by simp [APFPaper6.MarkWorld.partOn, weight], by simp [APFPaper6.MarkWorld.partOn, weight], ?_, ?_⟩
  · simp [APFPaper6.MarkWorld.partOn, weight, fluxNum]; ring
  · simp [APFPaper6.MarkWorld.partOn, weight, fluxPartNum]; ring

theorem complex_multiple_of_products (A B A' B' : ℂ) (α : ℝ) (hα : 0 < α) (hab : A ≠ 0 ∨ B ≠ 0)
    (h0 : Complex.normSq A' = α * Complex.normSq A)
    (h2 : (starRingEnd ℂ) A' * B' = (α : ℂ) * ((starRingEnd ℂ) A * B)) :
    ∃ κ : ℂ, A' = κ * A ∧ B' = κ * B := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := hab.resolve_left (not_not.mpr hA)
    have hA' : A' = 0 := by
      rw [hA, Complex.normSq_zero, mul_zero] at h0
      exact Complex.normSq_eq_zero.mp h0
    exact ⟨B' / B, by rw [hA, hA', mul_zero], by field_simp⟩
  · have hA' : A' ≠ 0 := by
      intro h
      rw [h, Complex.normSq_zero] at h0
      have : Complex.normSq A = 0 := by
        rcases mul_eq_zero.mp h0.symm with h | h
        · exact absurd h hα.ne'
        · exact h
      exact hA (Complex.normSq_eq_zero.mp this)
    have e1 : (starRingEnd ℂ) A' * A' = (Complex.normSq A' : ℂ) := by rw [mul_comm]; exact Complex.mul_conj A'
    have e2 : A * (starRingEnd ℂ) A = (Complex.normSq A : ℂ) := Complex.mul_conj A
    have key : (starRingEnd ℂ) A' * (A * B' - A' * B) = 0 := by
      calc (starRingEnd ℂ) A' * (A * B' - A' * B)
          = A * ((starRingEnd ℂ) A' * B') - ((starRingEnd ℂ) A' * A') * B := by ring
        _ = A * ((α : ℂ) * ((starRingEnd ℂ) A * B)) - (Complex.normSq A' : ℂ) * B := by rw [h2, e1]
        _ = (α : ℂ) * (A * (starRingEnd ℂ) A) * B - ((α * Complex.normSq A : ℝ) : ℂ) * B := by
              rw [h0]; ring
        _ = 0 := by rw [e2]; push_cast; ring
    have hc : (starRingEnd ℂ) A' ≠ 0 := by
      intro h
      apply hA'
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    have hd : A * B' - A' * B = 0 := (mul_eq_zero.mp key).resolve_left hc
    refine ⟨A' / A, by field_simp, ?_⟩
    field_simp
    linear_combination hd

theorem with_one_link_of_count_one_four_record_weights_tell_numbers_apart_exactly_up_to_a_complex_multiple
    (v v' : Num4) (hv : weight v ≠ 0) (hv' : weight v' ≠ 0)
    (h : ∀ i, fourWeights v i * weight v' = fourWeights v' i * weight v) :
    ∃ κ : ℂ, APFSib.Place.cpart v' = κ • APFSib.Place.cpart v := by
  obtain ⟨w0, w1, w2, w3⟩ := the_four_weights v
  obtain ⟨w0', w1', w2', w3'⟩ := the_four_weights v'
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  rw [w0, w0'] at h0; rw [w1, w1'] at h1; rw [w2, w2'] at h2; rw [w3, w3'] at h3
  simp only [weight] at h0 h1 h2 h3 hv hv'
  set r : ℝ := (v.r : ℝ) with hr
  set x : ℝ := (v.x : ℝ) with hx
  set y : ℝ := (v.y : ℝ) with hy
  set z : ℝ := (v.z : ℝ) with hz
  set r' : ℝ := (v'.r : ℝ) with hr'
  set x' : ℝ := (v'.x : ℝ) with hx'
  set y' : ℝ := (v'.y : ℝ) with hy'
  set z' : ℝ := (v'.z : ℝ) with hz'
  have H0 : (r ^ 2 + x ^ 2) * (r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2) = (r' ^ 2 + x' ^ 2) * (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    rw [hr, hx, hy, hz, hr', hx', hy', hz']; exact_mod_cast h0
  have H1 : (y ^ 2 + z ^ 2) * (r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2) = (y' ^ 2 + z' ^ 2) * (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    rw [hr, hx, hy, hz, hr', hx', hy', hz']; exact_mod_cast h1
  have H2 : 8 * ((r - y) ^ 2 + (x - z) ^ 2) * (r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2) =
      8 * ((r' - y') ^ 2 + (x' - z') ^ 2) * (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    rw [hr, hx, hy, hz, hr', hx', hy', hz']; exact_mod_cast h2
  have H3 : 4 * ((r - z) ^ 2 + (x + y) ^ 2) * (r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2) =
      4 * ((r' - z') ^ 2 + (x' + y') ^ 2) * (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    rw [hr, hx, hy, hz, hr', hx', hy', hz']; exact_mod_cast h3
  have hN : r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := by
    rw [hr, hx, hy, hz]; exact_mod_cast hv
  have hN' : r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2 ≠ 0 := by
    rw [hr', hx', hy', hz']; exact_mod_cast hv'
  have hpos : 0 < r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hN)
  have hpos' : 0 < r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hN')
  have Hre : (r * y + x * z) * (r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2) =
      (r' * y' + x' * z') * (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    linear_combination (-1 / 16 : ℝ) * H2
  have Him : (r * z - x * y) * (r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2) =
      (r' * z' - x' * y') * (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    linear_combination (-1 / 8 : ℝ) * H3
  have hab : (⟨r, x⟩ : ℂ) ≠ 0 ∨ (⟨y, z⟩ : ℂ) ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not, Complex.ext_iff, Complex.zero_re, Complex.zero_im] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    apply hN
    rw [h1, h2, h3, h4]; ring
  obtain ⟨κ, hκ1, hκ2⟩ := complex_multiple_of_products ⟨r, x⟩ ⟨y, z⟩ ⟨r', x'⟩ ⟨y', z'⟩
    ((r' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2) / (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2))
    (div_pos hpos' hpos) hab
    (by
      rw [Complex.normSq_mk, Complex.normSq_mk]
      field_simp
      linear_combination -H0)
    (by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp
        linear_combination -Hre
      · simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im]
        field_simp
        linear_combination -Him)
  refine ⟨κ, ?_⟩
  funext i
  fin_cases i
  · simp only [APFSib.Place.cpart, Pi.smul_apply, smul_eq_mul]
    exact hκ1
  · simp only [APFSib.Place.cpart, Pi.smul_apply, smul_eq_mul]
    exact hκ2

end APFOne.Mirror
