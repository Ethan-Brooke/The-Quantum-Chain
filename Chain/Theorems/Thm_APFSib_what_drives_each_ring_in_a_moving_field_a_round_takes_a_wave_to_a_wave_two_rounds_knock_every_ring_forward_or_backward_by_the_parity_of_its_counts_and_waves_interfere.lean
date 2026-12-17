/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-16; not gated, not reviewed)
name: APFSib_what_drives_each_ring_in_a_moving_field_a_round_takes_a_wave_to_a_wave_two_rounds_knock_every_ring_forward_or_backward_by_the_parity_of_its_counts_and_waves_interfere
title: What drives each ring in a moving field: a round takes a wave to a wave; two rounds knock every ring forward or
 backward, by the parity of the wave's counts; and waves interfere
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 06:24 Pacific: "drives each ring there isn't derived. - derive it".
status: PROVED (standard axioms), on the tree's own tick (tickField), round (roundTicks, row 1641), turns and waveStep
 (row 484), with row 1981's reading of a held state as the number its outputs read.
statement: in words. A wave of counts m = (a, b, c) is a number turned a·x + b·y + c·z quarter turns at place
 (x, y, z): the field that turns by whole quarter turns from place to place.
 1. A tick on any axis takes a wave to the wave of the same counts, its number stepped by row 484's waveStep for the
    count along that axis.
 2. So a round takes a wave to the wave of the same counts, its number stepped by roundStep.
 3. Two rounds of a wave are its number times 8i where the three counts share a parity (all even or all odd), and
    times −8i where they do not: for every wave and every number, checked over the 64 counts modulo four.
 4. So two rounds act on every place's own number alike: at each place, 8 times the knock where the counts share a
    parity, 8 times the reverse knock where they do not.
 5. Read on rings: where a place's part on the heading with the axis is a held number, two rounds put the next held
    state there (counts sharing a parity) or the one before (counts not sharing one), at every place alike.
 6. Waves add, and two waves of the two kinds interfere: the sum of the still wave and the wave of counts (1, 0, 0),
    each of number (1 + i, 1 + i), holds 2 + 2i on both headings at the origin, a ring at held state 3, and two rounds
    later holds nought there.
note: What it shows. In a moving field the drive of each ring is the field's own wave content. A wave that turns by
 quarter turns from place to place drives every ring in it alike, one knock every two rounds, forward when its
 three counts share a parity (16 of the 64 counts, the still field among them, Sib 516) and backward when they do
 not (48). A ring where several waves meet is driven by their sum, and waves of the two kinds can cancel (6). In
 physics terms: a mode's phase per round is its frequency; the two kinds are the two signs of frequency over two
 rounds. By script, not typed: on any field, two rounds act on a place's own number as −4i, the reverse knock times
 four, and the rest arrives from the twenty-two places two steps away. What it does not show. Waves of other than
 whole quarter turns a step (their number is not a Gaussian integer); which waves a field holds; why a way's two
 parts are the ring's two outputs (call 1); why the ring is E4. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Definitions.Def_APFSib_AWaveOnAllThreeAxesItsRoundStepAndWhetherItsThreeQuarterTurnCountsShareAParity
import Definitions.Def_APFSib_TheRingAndTheNumbersSideBySideAKnockAndTheTwoOutputsReadingsTheWordsThatRunFromEachAndTheNumberEachHeldStateIsReadAs
import Definitions.Def_APFOne_SibsCarryingReadAsTwoComplexNumbersAddingAndReversingANumberTheComplexDeterminantOfTwoPairsAndAPairTimesAComplexNumber
import Theorems.Thm_APFOne_Sibs_grid_motion_at_nought_links_a_speed_limit_of_one_step_a_tick_the_back_tick_undoes_the_axes_alike_waves_and_their_dispersion_the_weights_flow_and_its_centres_velocity
import Theorems.Thm_APFOne_a_round_of_ticks_is_a_walk_on_the_eight_body_diagonals_the_relay_three_times_is_an_eighth_turn_two_rounds_are_the_knock_and_three_anticommuting_maps_multiply_to_the_knock
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.MovingDrive

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.GridMotion APFOne.RoundWalk APFSib.Links
  APFSib.RingAsNumber APFOne.SibsCarryingByComplexMultiples
open APFPaper6.MarkWorld (relay)

theorem coordOf_zero (m : V3) : coordOf 0 m = m.x := rfl
theorem coordOf_one (m : V3) : coordOf 1 m = m.y := rfl
theorem coordOf_two (m : V3) : coordOf 2 m = m.z := rfl

theorem it0 (q : Num4) : iTurn^[0] q = q := rfl
theorem it1 (q : Num4) : iTurn^[1] q = iTurn q := rfl
theorem it2 (q : Num4) : iTurn^[2] q = iTurn (iTurn q) := rfl
theorem it3 (q : Num4) : iTurn^[3] q = iTurn (iTurn (iTurn q)) := rfl

/-- The tick's step on a wave, at a place of phase `P`, for count `n` along the ticked axis. -/
theorem tick_core (P n : ℤ) (q : Num4) :
    (⟨(relay (turns (P + -n) q)).r, (relay (turns (P + -n) q)).x,
      (relay (turns (P + n) q)).y, (relay (turns (P + n) q)).z⟩ : Num4) = turns P (waveStep n q) := by
  rw [← turns_relay, ← turns_relay, ← turns_add, ← turns_add]
  obtain ⟨h1, h2⟩ := turns_with P (turns (-n) (relay q)) (waveStep n q) rfl rfl
  obtain ⟨h3, h4⟩ := turns_against P (turns n (relay q)) (waveStep n q) rfl rfl
  ext
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- **1.** A tick on any axis takes a wave to the wave of the same counts. -/
theorem a_tick_takes_a_wave_to_a_wave (k : Fin 3) (m : V3) (q : Num4) :
    tickField k (wave3 m q) = wave3 m (waveStep (coordOf k m) q) := by
  funext p
  match k with
  | ⟨0, _⟩ =>
    simp only [tickField, wave3, behind, ahead, coordOf]
    rw [show phaseAt m ⟨p.x - 1, p.y, p.z⟩ = phaseAt m p + -m.x by simp only [phaseAt]; ring,
      show phaseAt m ⟨p.x + 1, p.y, p.z⟩ = phaseAt m p + m.x by simp only [phaseAt]; ring]
    exact tick_core _ _ _
  | ⟨1, _⟩ =>
    simp only [tickField, wave3, behind, ahead, coordOf]
    rw [show phaseAt m ⟨p.x, p.y - 1, p.z⟩ = phaseAt m p + -m.y by simp only [phaseAt]; ring,
      show phaseAt m ⟨p.x, p.y + 1, p.z⟩ = phaseAt m p + m.y by simp only [phaseAt]; ring]
    exact tick_core _ _ _
  | ⟨2, _⟩ =>
    simp only [tickField, wave3, behind, ahead, coordOf]
    rw [show phaseAt m ⟨p.x, p.y, p.z - 1⟩ = phaseAt m p + -m.z by simp only [phaseAt]; ring,
      show phaseAt m ⟨p.x, p.y, p.z + 1⟩ = phaseAt m p + m.z by simp only [phaseAt]; ring]
    exact tick_core _ _ _

/-- **2.** A round takes a wave to the wave of the same counts. -/
theorem a_round_takes_a_wave_to_a_wave (m : V3) (q : Num4) :
    roundTicks (wave3 m q) = wave3 m (roundStep m q) := by
  simp only [roundTicks, a_tick_takes_a_wave_to_a_wave, coordOf_zero, coordOf_one, coordOf_two, roundStep]

theorem waveStep_mod (n : ℤ) (q : Num4) : waveStep n q = waveStep (n % 4) q := by
  have e1 : (-n) % 4 = (-(n % 4)) % 4 := by omega
  have e2 : (n % 4) % 4 = n % 4 := by omega
  unfold waveStep turns
  rw [e1, e2]

theorem roundStep_mod (m : V3) (q : Num4) :
    roundStep m q = roundStep ⟨m.x % 4, m.y % 4, m.z % 4⟩ q := by
  simp only [roundStep]
  rw [waveStep_mod m.y, waveStep_mod m.z, waveStep_mod m.x]

theorem relay_add4 (a b : Num4) : relay (add4 a b) = add4 (relay a) (relay b) := by
  ext <;> simp [relay, add4] <;> ring

theorem relay_scaleN (c : ℤ) (a : Num4) : relay (scaleN c a) = scaleN c (relay a) := by
  ext <;> simp [relay, scaleN] <;> ring

theorem iTurn_add4 (a b : Num4) : iTurn (add4 a b) = add4 (iTurn a) (iTurn b) := by
  rw [the_common_knock, the_common_knock, the_common_knock]
  ext <;> simp only [add4] <;> ring

theorem iTurn_scaleN (c : ℤ) (q : Num4) : iTurn (scaleN c q) = scaleN c (iTurn q) := by
  rw [the_common_knock, the_common_knock]
  ext <;> simp only [scaleN] <;> ring

theorem turns_add4 (n : ℤ) (a b : Num4) : turns n (add4 a b) = add4 (turns n a) (turns n b) := by
  simp only [turns]
  induction (n % 4).toNat generalizing a b with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, iTurn_add4, ih]

theorem turns_scaleN (n c : ℤ) (q : Num4) : turns n (scaleN c q) = scaleN c (turns n q) := by
  simp only [turns]
  induction (n % 4).toNat generalizing q with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iTurn_scaleN, ih]

theorem waveStep_add4 (n : ℤ) (a b : Num4) : waveStep n (add4 a b) = add4 (waveStep n a) (waveStep n b) := by
  simp only [waveStep]
  rw [relay_add4, turns_add4, turns_add4]
  ext <;> simp [add4]

theorem waveStep_scaleN (n c : ℤ) (a : Num4) : waveStep n (scaleN c a) = scaleN c (waveStep n a) := by
  simp only [waveStep]
  rw [relay_scaleN, turns_scaleN, turns_scaleN]
  ext <;> simp [scaleN]

theorem roundStep_add4 (m : V3) (a b : Num4) : roundStep m (add4 a b) = add4 (roundStep m a) (roundStep m b) := by
  simp only [roundStep, waveStep_add4]

theorem roundStep_scaleN (m : V3) (c : ℤ) (a : Num4) : roundStep m (scaleN c a) = scaleN c (roundStep m a) := by
  simp only [roundStep, waveStep_scaleN]

theorem decomp (q : Num4) :
    q = add4 (add4 (scaleN q.r (unitNum 0)) (scaleN q.x (unitNum 1)))
      (add4 (scaleN q.y (unitNum 2)) (scaleN q.z (unitNum 3))) := by
  ext <;> simp [add4, scaleN, unitNum]

/-- The 64 counts modulo four, on the four unit numbers, by the kernel. -/
theorem two_round_steps_on_units : ∀ a b c j : Fin 4,
    (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (unitNum j))).r =
        (scaleN 8 (turns (twoRoundTurn ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩) (unitNum j))).r ∧
      (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (unitNum j))).x =
        (scaleN 8 (turns (twoRoundTurn ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩) (unitNum j))).x ∧
      (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (unitNum j))).y =
        (scaleN 8 (turns (twoRoundTurn ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩) (unitNum j))).y ∧
      (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (unitNum j))).z =
        (scaleN 8 (turns (twoRoundTurn ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩) (unitNum j))).z := by
  decide +kernel

/-- The 64 counts modulo four, every number. -/
theorem two_round_steps_core (a b c : Fin 4) (q : Num4) :
    roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ q) =
      scaleN 8 (turns (twoRoundTurn ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩) q) := by
  have hb : ∀ j : Fin 4, roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩ (roundStep ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩
      (unitNum j)) = scaleN 8 (turns (twoRoundTurn ⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩) (unitNum j)) := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := two_round_steps_on_units a b c j
    ext
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  rw [decomp q]
  simp only [roundStep_add4, roundStep_scaleN, turns_add4, turns_scaleN, hb]
  ext <;> simp [add4, scaleN] <;> ring

theorem twoRoundTurn_mod (m : V3) : twoRoundTurn ⟨m.x % 4, m.y % 4, m.z % 4⟩ = twoRoundTurn m := by
  have px : m.x % 4 % 2 = m.x % 2 := by omega
  have py : m.y % 4 % 2 = m.y % 2 := by omega
  have pz : m.z % 4 % 2 = m.z % 2 := by omega
  simp only [twoRoundTurn, sameParity, px, py, pz]

/-- **3.** Two rounds of a wave: its number times 8i or −8i, by the parity of its counts. -/
theorem two_rounds_of_a_wave (m : V3) (q : Num4) :
    roundTicks (roundTicks (wave3 m q)) = wave3 m (scaleN 8 (turns (twoRoundTurn m) q)) := by
  rw [a_round_takes_a_wave_to_a_wave, a_round_takes_a_wave_to_a_wave, roundStep_mod m q,
    roundStep_mod m]
  have hx : 0 ≤ m.x % 4 ∧ m.x % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hy : 0 ≤ m.y % 4 ∧ m.y % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hz : 0 ≤ m.z % 4 ∧ m.z % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have core := two_round_steps_core ⟨(m.x % 4).toNat, by omega⟩ ⟨(m.y % 4).toNat, by omega⟩
    ⟨(m.z % 4).toNat, by omega⟩ q
  have cx : (((⟨(m.x % 4).toNat, by omega⟩ : Fin 4) : ℕ) : ℤ) = m.x % 4 := by simp; omega
  have cy : (((⟨(m.y % 4).toNat, by omega⟩ : Fin 4) : ℕ) : ℤ) = m.y % 4 := by simp; omega
  have cz : (((⟨(m.z % 4).toNat, by omega⟩ : Fin 4) : ℕ) : ℤ) = m.z % 4 := by simp; omega
  rw [cx, cy, cz, twoRoundTurn_mod] at core
  rw [core]

/-- **4.** Two rounds act on every place's own number alike. -/
theorem two_rounds_act_on_every_place_alike (m : V3) (q : Num4) (p : V3) :
    roundTicks (roundTicks (wave3 m q)) p = scaleN 8 (turns (twoRoundTurn m) (wave3 m q p)) := by
  rw [two_rounds_of_a_wave]
  simp only [wave3]
  rw [turns_scaleN, turns_add, turns_add, add_comm]

theorem the_knock_on_a_held_number (c : Fin 4) : numKnock (heldNumber c) = heldNumber (c + 1) := by
  revert c; decide

theorem fin4_add_three (c : Fin 4) : c + 1 + 1 + 1 = c + 3 := by
  revert c; decide

theorem held_reads (e : Fin 4) : numP (heldNumber e) = ringP e ∧ numQ (heldNumber e) = ringQ e := by
  revert e; decide

theorem sides_scaled (z : ℤ × ℤ) : numP (8 * z.1, 8 * z.2) = numP z ∧ numQ (8 * z.1, 8 * z.2) = numQ z := by
  simp only [numP, numQ]
  exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

theorem with_part_of_turns_one (q : Num4) : ((turns 1 q).r, (turns 1 q).x) = numKnock (q.r, q.x) := by
  simp [turns, the_common_knock, numKnock]

theorem with_part_of_turns_three (q : Num4) :
    ((turns 3 q).r, (turns 3 q).x) = numKnock (numKnock (numKnock (q.r, q.x))) := by
  simp [turns, it3, the_common_knock, numKnock]

/-- **5a.** Counts sharing a parity: every ring on the with heading is knocked forward, at every place. -/
theorem where_the_counts_share_a_parity_every_ring_is_knocked_forward (m : V3) (q : Num4) (p : V3) (c : Fin 4)
    (hs : sameParity m = true) (hw : ((wave3 m q p).r, (wave3 m q p).x) = heldNumber c) :
    numP ((roundTicks (roundTicks (wave3 m q)) p).r, (roundTicks (roundTicks (wave3 m q)) p).x) = ringP (c + 1) ∧
      numQ ((roundTicks (roundTicks (wave3 m q)) p).r, (roundTicks (roundTicks (wave3 m q)) p).x) =
        ringQ (c + 1) := by
  have ht : twoRoundTurn m = 1 := by simp [twoRoundTurn, hs]
  rw [two_rounds_act_on_every_place_alike, ht]
  have h1 := with_part_of_turns_one (wave3 m q p)
  rw [hw, the_knock_on_a_held_number] at h1
  have hs8 := sides_scaled ((turns 1 (wave3 m q p)).r, (turns 1 (wave3 m q p)).x)
  simp only [scaleN]
  rw [hs8.1, hs8.2, h1]
  exact held_reads _

/-- **5b.** Counts not sharing a parity: every ring on the with heading is knocked backward, at every place. -/
theorem where_the_counts_do_not_share_a_parity_every_ring_is_knocked_backward (m : V3) (q : Num4) (p : V3)
    (c : Fin 4) (hs : sameParity m = false) (hw : ((wave3 m q p).r, (wave3 m q p).x) = heldNumber c) :
    numP ((roundTicks (roundTicks (wave3 m q)) p).r, (roundTicks (roundTicks (wave3 m q)) p).x) = ringP (c + 3) ∧
      numQ ((roundTicks (roundTicks (wave3 m q)) p).r, (roundTicks (roundTicks (wave3 m q)) p).x) =
        ringQ (c + 3) := by
  have ht : twoRoundTurn m = 3 := by simp [twoRoundTurn, hs]
  rw [two_rounds_act_on_every_place_alike, ht]
  have h3 := with_part_of_turns_three (wave3 m q p)
  rw [hw, the_knock_on_a_held_number, the_knock_on_a_held_number, the_knock_on_a_held_number] at h3
  have hs8 := sides_scaled ((turns 3 (wave3 m q p)).r, (turns 3 (wave3 m q p)).x)
  simp only [scaleN]
  rw [hs8.1, hs8.2, h3, fin4_add_three c]
  exact held_reads _

theorem tickField_add (k : Fin 3) (ψ φ : V3 → Num4) :
    tickField k (fun p => add4 (ψ p) (φ p)) = fun p => add4 (tickField k ψ p) (tickField k φ p) := by
  funext p
  simp only [tickField]
  rw [relay_add4, relay_add4]
  ext <;> simp only [add4]

theorem roundTicks_add (ψ φ : V3 → Num4) :
    roundTicks (fun p => add4 (ψ p) (φ p)) = fun p => add4 (roundTicks ψ p) (roundTicks φ p) := by
  simp only [roundTicks, tickField_add]

/-- **6.** Two waves of the two kinds interfere: a ring at held state 3 at the origin, nought two rounds later. -/
theorem two_waves_of_the_two_kinds_can_bring_a_ring_to_nought :
    add4 (wave3 ⟨0, 0, 0⟩ ⟨1, 1, 1, 1⟩ ⟨0, 0, 0⟩) (wave3 ⟨1, 0, 0⟩ ⟨1, 1, 1, 1⟩ ⟨0, 0, 0⟩) = ⟨2, 2, 2, 2⟩ ∧
      roundTicks (roundTicks (fun p => add4 (wave3 ⟨0, 0, 0⟩ ⟨1, 1, 1, 1⟩ p)
        (wave3 ⟨1, 0, 0⟩ ⟨1, 1, 1, 1⟩ p))) ⟨0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  constructor
  · simp [add4, wave3, phaseAt, turns, it0]
  · rw [roundTicks_add, roundTicks_add]
    simp only [two_rounds_act_on_every_place_alike]
    simp [add4, wave3, phaseAt, twoRoundTurn, sameParity, turns, it0, it3, the_common_knock, scaleN]

end APFSib.MovingDrive
