/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_Sibs_grid_motion_at_nought_links_a_speed_limit_of_one_step_a_tick_the_back_tick_undoes_the_axes_alike_waves_and_their_dispersion_the_weights_flow_and_its_centres_velocity
title: Sib's grid motion, in tree form. At nought links: a speed limit of one step a tick; each part goes exactly one
 step; the back tick undoes the tick up to two, and the tick the back tick; the axes alike; a wave along an axis ticks
 to a wave of the same wavelength, its step's square fixed by its trace and the knock, its weight doubled; a place sends
 twice its weight and receives from its two neighbours; the weight summed doubles; and the centre of the weight moves
 by what goes ahead less what goes behind
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 07:21 Pacific: "pursue the lead, and check on sibs,
 velocity, and motion items. Make sure those are attached to the spine also." A direction; not a ruling. Sib's MSG 232
 (06:20), section 4, and her check file Mechanics/GridMotion.lean (15fb8f3b…6371), built at this seat with her results:
 every audited statement on the three standard axioms at most. Her theorems are carried here with their proofs, in this
 seat's namespace, on the definitions beside this file.
status: PROVED, of the definitions on file. SUPPLIED: the world of marks' tick tickField and its relay, which by row 450
 is a round of the rule; the rule rests on rulings of which 20 Nov 13:28 and half of 19 Nov 13:31 are not on the 39
 (NOTE 448).
statement: in words, as Sib's MSG 232, section 4, numbers them.
 1, 2. Speed limit: a field nought outside a box of reach n is nought outside reach n + 1 after a tick; a number at one
    place reaches, in n ticks along any axes, nothing more than n steps away along any axis.
 3. Exactly one step: the part with the axis goes one place ahead, the part against it one place behind.
 4, 5. Running backwards: the back tick undoes the tick up to the factor two, and the tick undoes the back tick, so a
    tick loses nothing.
 6. The axes alike: a tick along the next axis of the field carried round the diagonal is the tick carried round.
 7. Free motion: a wave along an axis with n quarter turns a step ticks to a wave of the same wavelength, its number
    stepped by waveStep n.
 8. Dispersion: waveStep n done twice is its trace times it plus twice the knock.
 9. The wave's step doubles the weight.
 10, 11. Local flow: a place sends twice its weight, ahead and behind together, and the weight at a place after a tick
    is what the place behind sent ahead plus what the place ahead sent behind; what goes ahead less what goes behind is
    4(xy - rz).
 12. The weight law: summed over every place, for a field nought off a finite set, the weight doubles in each tick.
 13. Velocity: coordinate times weight, summed, is twice what it was plus 4 times the sum of (xy - rz); with the weight
    doubled, the centre of the weight moves in one tick by 2 times the sum of (xy - rz) over the summed weight.
note: Beside the chain, not under it. Sib's correction of 7 December stands in statement 13: the centre moves by what is
 sent ahead less what is sent behind, not by the difference of the two headings' weights. WHAT IT DOES NOT SHOW (her
 MSG 232): waves of other than whole quarter turns a step; anything through the tube form's links; a limit to
 continuous motion, a mass or an energy; that any of this is forced by the inputs. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFOne_SibsGridMotionABoxOfReachTheBackTickTheFieldCarriedRoundAWaveAlongAnAxisItsStepAndWhatAPlaceSendsAheadAndBehind
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFPaper6.MarkWorld (relay)

namespace APFOne.GridMotion

theorem relay_zero : relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by decide

theorem not_inBox_behind (k : Fin 3) (c : V3) (n : ℤ) (p : V3) (h : ¬ InBox c (n + 1) p) :
    ¬ InBox c n (behind k p) := by
  intro h'; apply h; fin_cases k <;> simp [InBox, behind] at h' ⊢ <;> omega

theorem not_inBox_ahead (k : Fin 3) (c : V3) (n : ℤ) (p : V3) (h : ¬ InBox c (n + 1) p) :
    ¬ InBox c n (ahead k p) := by
  intro h'; apply h; fin_cases k <;> simp [InBox, ahead] at h' ⊢ <;> omega

/-- 1. One tick along any axis carries nothing more than one step: a field nought outside a box of reach `n`
is, after the tick, nought outside the box of reach `n + 1`. -/
theorem one_tick_carries_nothing_more_than_one_step (k : Fin 3) (c : V3) (n : ℤ) (ψ : V3 → Num4)
    (h : NoughtOutside c n ψ) : NoughtOutside c (n + 1) (tickField k ψ) := by
  intro p hp
  have h1 := h _ (not_inBox_behind k c n p hp)
  have h2 := h _ (not_inBox_ahead k c n p hp)
  simp only [tickField, h1, h2, relay_zero]

/-- 2. So a number held at one place reaches, in `n` ticks along any axes, no place more than `n` steps away
along any axis. -/
theorem in_n_ticks_a_number_at_one_place_reaches_nothing_more_than_n_steps_away
    (l : List (Fin 3)) (c : V3) (q : Num4) :
    NoughtOutside c l.length (runTicks l (onlyAt c q)) := by
  suffices H : ∀ (l : List (Fin 3)) (n : ℤ) (ψ : V3 → Num4), NoughtOutside c n ψ →
      NoughtOutside c (n + l.length) (runTicks l ψ) by
    have h0 : NoughtOutside c 0 (onlyAt c q) := by
      intro p hp
      have hne : p ≠ c := by
        rintro rfl; apply hp; simp [InBox]
      simp [onlyAt, hne]
    simpa using H l 0 _ h0
  intro l
  induction l with
  | nil => intro n ψ h; simpa [runTicks] using h
  | cons k l ih =>
    intro n ψ h
    have := ih (n + 1) _ (one_tick_carries_nothing_more_than_one_step k c n ψ h)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at this ⊢
    rwa [show n + (↑l.length + 1) = n + 1 + ↑l.length by ring]

theorem behind_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  fin_cases k <;> simp [behind, ahead]

theorem ahead_behind (k : Fin 3) (p : V3) : ahead k (behind k p) = p := by
  fin_cases k <;> simp [behind, ahead]

theorem ahead_ahead_ne (k : Fin 3) (p : V3) : ahead k (ahead k p) ≠ p := by
  intro h; fin_cases k <;> simp [ahead, V3.ext_iff] at h <;> omega

theorem behind_behind_ne (k : Fin 3) (p : V3) : behind k (behind k p) ≠ p := by
  intro h; fin_cases k <;> simp [behind, V3.ext_iff] at h <;> omega

/-- 3. And it is exactly one step: one tick on a number at `c` leaves at the place ahead the part with the axis
of what `c` relays, and at the place behind the part against it. -/
theorem the_part_with_the_axis_goes_one_step_ahead_and_the_part_against_it_one_step_behind
    (k : Fin 3) (c : V3) (q : Num4) :
    tickField k (onlyAt c q) (ahead k c) = ⟨(relay q).r, (relay q).x, 0, 0⟩ ∧
      tickField k (onlyAt c q) (behind k c) = ⟨0, 0, (relay q).y, (relay q).z⟩ := by
  constructor
  · simp only [tickField, behind_ahead, onlyAt, if_true, if_neg (ahead_ahead_ne k c), relay_zero]
  · simp only [tickField, ahead_behind, onlyAt, if_true, if_neg (behind_behind_ne k c), relay_zero]

theorem relayBack_relay (q : Num4) : relayBack (relay q) = ⟨2 * q.r, 2 * q.x, 2 * q.y, 2 * q.z⟩ := by
  simp only [relayBack, relay]; ext <;> simp <;> ring

theorem relay_relayBack (q : Num4) : relay (relayBack q) = ⟨2 * q.r, 2 * q.x, 2 * q.y, 2 * q.z⟩ := by
  simp only [relayBack, relay]; ext <;> simp <;> ring

/-- 4. The back tick undoes the tick, up to the factor two. -/
theorem the_back_tick_undoes_the_tick_up_to_two (k : Fin 3) (ψ : V3 → Num4) :
    backTick k (tickField k ψ) = twice ψ := by
  funext p
  simp only [backTick, tickField, behind_ahead, ahead_behind]
  rw [show (⟨(relay (ψ p)).r, (relay (ψ p)).x, (relay (ψ p)).y, (relay (ψ p)).z⟩ : Num4) = relay (ψ p) from rfl,
    relayBack_relay]
  rfl

/-- 5. And the tick undoes the back tick, up to the factor two. So a tick loses nothing and keeps no record. -/
theorem the_tick_undoes_the_back_tick_up_to_two (k : Fin 3) (φ : V3 → Num4) :
    tickField k (backTick k φ) = twice φ := by
  funext p
  simp only [backTick, tickField, behind_ahead, ahead_behind, relay_relayBack]
  rfl

/-- 6. A tick along the next axis of the field carried round is the field's tick carried round. -/
theorem a_tick_along_the_next_axis_of_the_field_carried_round_is_the_tick_carried_round
    (k : Fin 3) (ψ : V3 → Num4) :
    tickField (k + 1) (carryRound ψ) = carryRound (tickField k ψ) := by
  funext p
  fin_cases k <;> rfl

theorem iTurn_relay (q : Num4) : iTurn (relay q) = relay (iTurn q) := by
  simp only [iTurn, turnInPlace, qmul, relay]; ext <;> simp <;> ring

theorem iTurn_four (q : Num4) : iTurn^[4] q = q := by
  simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id, iTurn, turnInPlace, qmul]
  ext <;> simp

theorem iterate_mod (m : ℕ) (q : Num4) : iTurn^[m] q = iTurn^[m % 4] q := by
  conv_lhs => rw [← Nat.mod_add_div m 4]
  rw [Function.iterate_add_apply]
  congr 1
  induction m / 4 with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, iTurn_four, ih]

theorem turns_add (a b : ℤ) (q : Num4) : turns a (turns b q) = turns (a + b) q := by
  simp only [turns]
  rw [← Function.iterate_add_apply, iterate_mod]
  congr 2
  omega

theorem turns_relay (n : ℤ) (q : Num4) : turns n (relay q) = relay (turns n q) := by
  simp only [turns]
  induction (n % 4).toNat generalizing q with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iTurn_relay, ih]

theorem turns_parts (n : ℤ) (q : Num4) :
    (turns n q).r = (turns n ⟨q.r, q.x, 0, 0⟩).r ∧ (turns n q).x = (turns n ⟨q.r, q.x, 0, 0⟩).x ∧
      (turns n q).y = (turns n ⟨0, 0, q.y, q.z⟩).y ∧ (turns n q).z = (turns n ⟨0, 0, q.y, q.z⟩).z := by
  simp only [turns]
  induction (n % 4).toNat generalizing q with
  | zero => simp
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3, h4⟩ := ih q
    simp only [iTurn, turnInPlace, qmul] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem turns_with (m : ℤ) (A B : Num4) (h1 : A.r = B.r) (h2 : A.x = B.x) :
    (turns m A).r = (turns m B).r ∧ (turns m A).x = (turns m B).x := by
  obtain ⟨a1, a2, -, -⟩ := turns_parts m A
  obtain ⟨b1, b2, -, -⟩ := turns_parts m B
  rw [a1, a2, b1, b2, h1, h2]; exact ⟨rfl, rfl⟩

theorem turns_against (m : ℤ) (A B : Num4) (h1 : A.y = B.y) (h2 : A.z = B.z) :
    (turns m A).y = (turns m B).y ∧ (turns m A).z = (turns m B).z := by
  obtain ⟨-, -, a1, a2⟩ := turns_parts m A
  obtain ⟨-, -, b1, b2⟩ := turns_parts m B
  rw [a1, a2, b1, b2, h1, h2]; exact ⟨rfl, rfl⟩

theorem wave_core (n c : ℤ) (q : Num4) :
    (⟨(relay (turns (n * (c - 1)) q)).r, (relay (turns (n * (c - 1)) q)).x,
      (relay (turns (n * (c + 1)) q)).y, (relay (turns (n * (c + 1)) q)).z⟩ : Num4) =
      turns (n * c) (waveStep n q) := by
  rw [← turns_relay, ← turns_relay, show n * (c - 1) = n * c + -n by ring,
    show n * (c + 1) = n * c + n by ring, ← turns_add, ← turns_add]
  obtain ⟨h1, h2⟩ := turns_with (n * c) (turns (-n) (relay q)) (waveStep n q) rfl rfl
  obtain ⟨h3, h4⟩ := turns_against (n * c) (turns n (relay q)) (waveStep n q) rfl rfl
  ext
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- 7. A wave along an axis, any whole number of quarter turns per step, ticks along that axis to a wave of
the same steps: free motion keeps the wavelength, and steps the wave's number by `waveStep`. -/
theorem a_wave_ticked_along_its_axis_is_a_wave_of_the_same_wavelength (k : Fin 3) (n : ℤ) (q : Num4) :
    tickField k (wave k n q) = wave k n (waveStep n q) := by
  funext p
  fin_cases k
  · exact wave_core n p.x q
  · exact wave_core n p.y q
  · exact wave_core n p.z q

theorem turns_mod (n : ℤ) (q : Num4) : turns n q = iTurn^[(n % 4).toNat] q := rfl

theorem waveStep_cases (n : ℤ) :
    ∃ m : ℕ, m < 4 ∧ (n % 4).toNat = m ∧ ((-n) % 4).toNat = (4 - m) % 4 ∧ ((n + 1) % 4).toNat = (m + 1) % 4 := by
  refine ⟨(n % 4).toNat, ?_, rfl, ?_, ?_⟩ <;> omega

/-- 8. The wave's step, done twice, is its trace times it plus twice the knock: with `t` the turns by `-n` less
the turns by `n + 1`, the step squared is `t` of the step plus two quarter turns' worth of the knock. This is
the wave's dispersion: each of its two frequencies is a root of one quadratic fixed by its wavelength. -/
theorem the_waves_step_twice_is_its_trace_times_it_plus_twice_the_knock (n : ℤ) (q : Num4) :
    waveStep n (waveStep n q) =
      ⟨(turns (-n) (waveStep n q)).r - (turns (n + 1) (waveStep n q)).r + 2 * (iTurn q).r,
       (turns (-n) (waveStep n q)).x - (turns (n + 1) (waveStep n q)).x + 2 * (iTurn q).x,
       (turns (-n) (waveStep n q)).y - (turns (n + 1) (waveStep n q)).y + 2 * (iTurn q).y,
       (turns (-n) (waveStep n q)).z - (turns (n + 1) (waveStep n q)).z + 2 * (iTurn q).z⟩ := by
  obtain ⟨m, hm, h1, h2, h3⟩ := waveStep_cases n
  simp only [waveStep, turns_mod, h1, h2, h3]
  interval_cases m <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.reduceMod, Nat.reduceSub,
      iTurn, turnInPlace, qmul, relay] <;> ext <;> simp <;> ring

/-- 9. And the step doubles the weight, as a tick does. -/
theorem the_waves_step_doubles_the_weight (n : ℤ) (q : Num4) : wt (waveStep n q) = 2 * wt q := by
  obtain ⟨m, hm, h1, h2, h3⟩ := waveStep_cases n
  simp only [wt, waveStep, turns_mod, h1, h2]
  interval_cases m <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.reduceMod, Nat.reduceSub,
      iTurn, turnInPlace, qmul, relay] <;> ring

/-- 10. The local flow. A place sends twice its weight, ahead and behind together; and the weight at a place
after a tick is what the place behind sent ahead plus what the place ahead sent behind. -/
theorem a_place_sends_twice_its_weight_and_receives_from_its_two_neighbours (k : Fin 3) (ψ : V3 → Num4)
    (p : V3) :
    sentAhead (ψ p) + sentBehind (ψ p) = 2 * wt (ψ p) ∧
      wt (tickField k ψ p) = sentAhead (ψ (behind k p)) + sentBehind (ψ (ahead k p)) := by
  constructor
  · simp only [sentAhead, sentBehind, wt, relay]; ring
  · simp only [wt, tickField, sentAhead, sentBehind]; ring

/-- 11. The sending's difference: what goes ahead less what goes behind is four times `x y - r z`. -/
theorem what_goes_ahead_less_what_goes_behind (q : Num4) :
    sentAhead q - sentBehind q = 4 * (q.x * q.y - q.r * q.z) := by
  simp only [sentAhead, sentBehind, relay]; ring

theorem ahead_injective (k : Fin 3) : Function.Injective (ahead k) := by
  intro a b h
  have := congrArg (behind k) h
  rwa [behind_ahead, behind_ahead] at this

theorem behind_injective (k : Fin 3) : Function.Injective (behind k) := by
  intro a b h
  have := congrArg (ahead k) h
  rwa [ahead_behind, ahead_behind] at this

theorem sum_from_behind (k : Fin 3) (S : Finset V3) (ψ : V3 → Num4) (hS : ∀ p, p ∉ S → ψ p = ⟨0, 0, 0, 0⟩)
    (g : V3 → Num4 → ℤ) (hg : ∀ p, g p ⟨0, 0, 0, 0⟩ = 0) :
    ∑ p ∈ oneStep k S, g p (ψ (behind k p)) = ∑ q ∈ S, g (ahead k q) (ψ q) := by
  rw [oneStep, ← Finset.sum_subset (s₁ := S.image (ahead k)) Finset.subset_union_left, Finset.sum_image]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [behind_ahead]
  · intro a _ b _ h; exact ahead_injective k h
  · intro p _ hp
    have : behind k p ∉ S := by
      intro hb; apply hp; exact Finset.mem_image.2 ⟨_, hb, ahead_behind k p⟩
    rw [hS _ this, hg]

theorem sum_from_ahead (k : Fin 3) (S : Finset V3) (ψ : V3 → Num4) (hS : ∀ p, p ∉ S → ψ p = ⟨0, 0, 0, 0⟩)
    (g : V3 → Num4 → ℤ) (hg : ∀ p, g p ⟨0, 0, 0, 0⟩ = 0) :
    ∑ p ∈ oneStep k S, g p (ψ (ahead k p)) = ∑ q ∈ S, g (behind k q) (ψ q) := by
  rw [oneStep, ← Finset.sum_subset (s₁ := S.image (behind k)) Finset.subset_union_right, Finset.sum_image]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [ahead_behind]
  · intro a _ b _ h; exact behind_injective k h
  · intro p _ hp
    have : ahead k p ∉ S := by
      intro hb; apply hp; exact Finset.mem_image.2 ⟨_, hb, behind_ahead k p⟩
    rw [hS _ this, hg]

/-- 12. The weight, summed over every place, doubles in each tick. -/
theorem summed_over_the_places_the_weight_doubles_in_each_tick (k : Fin 3) (S : Finset V3) (ψ : V3 → Num4)
    (hS : ∀ p, p ∉ S → ψ p = ⟨0, 0, 0, 0⟩) :
    ∑ p ∈ oneStep k S, wt (tickField k ψ p) = 2 * ∑ q ∈ S, wt (ψ q) := by
  have e : ∀ p, wt (tickField k ψ p) = sentAhead (ψ (behind k p)) + sentBehind (ψ (ahead k p)) :=
    fun p => (a_place_sends_twice_its_weight_and_receives_from_its_two_neighbours k ψ p).2
  simp only [e, Finset.sum_add_distrib]
  rw [sum_from_behind k S ψ hS (fun _ q => sentAhead q) (fun _ => by decide),
    sum_from_ahead k S ψ hS (fun _ q => sentBehind q) (fun _ => by decide), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ =>
    (a_place_sends_twice_its_weight_and_receives_from_its_two_neighbours k ψ q).1

theorem coord_ahead (k : Fin 3) (q : V3) : coord k (ahead k q) = coord k q + 1 := by
  fin_cases k <;> rfl

theorem coord_behind (k : Fin 3) (q : V3) : coord k (behind k q) = coord k q - 1 := by
  fin_cases k <;> rfl

/-- 13. The centre of the weight. Summed over the places, coordinate times weight after a tick is twice what
it was, plus four times the sum of `x y - r z`. With the weight itself doubled, the centre moves in one tick by
twice the sum of `x y - r z` over the sum of the weight: what goes ahead less what goes behind. -/
theorem in_each_tick_the_centre_of_the_weight_moves_by_what_goes_ahead_less_what_goes_behind
    (k : Fin 3) (S : Finset V3) (ψ : V3 → Num4) (hS : ∀ p, p ∉ S → ψ p = ⟨0, 0, 0, 0⟩) :
    ∑ p ∈ oneStep k S, coord k p * wt (tickField k ψ p) =
      2 * ∑ q ∈ S, coord k q * wt (ψ q) + 4 * ∑ q ∈ S, ((ψ q).x * (ψ q).y - (ψ q).r * (ψ q).z) := by
  have e : ∀ p, coord k p * wt (tickField k ψ p) =
      coord k p * sentAhead (ψ (behind k p)) + coord k p * sentBehind (ψ (ahead k p)) := fun p => by
    rw [(a_place_sends_twice_its_weight_and_receives_from_its_two_neighbours k ψ p).2]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [sum_from_behind k S ψ hS (fun p q => coord k p * sentAhead q) (fun _ => by simp [sentAhead, relay]),
    sum_from_ahead k S ψ hS (fun p q => coord k p * sentBehind q) (fun _ => by simp [sentBehind, relay]),
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 := (a_place_sends_twice_its_weight_and_receives_from_its_two_neighbours k ψ q).1
  have h2 := what_goes_ahead_less_what_goes_behind (ψ q)
  rw [coord_ahead, coord_behind]
  linear_combination coord k q * h1 + h2

end APFOne.GridMotion
