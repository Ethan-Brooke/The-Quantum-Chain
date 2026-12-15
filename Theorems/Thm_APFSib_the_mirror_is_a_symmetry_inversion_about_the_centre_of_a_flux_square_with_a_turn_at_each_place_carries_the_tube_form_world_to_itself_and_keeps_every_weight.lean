/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_the_mirror_is_a_symmetry_inversion_about_the_centre_of_a_flux_square_with_a_turn_at_each_place_carries_the_tube_form_world_to_itself_and_keeps_every_weight
title: The mirror is a symmetry: inversion about the centre of a flux square, with a turn at each place, carries the
 tube form's world to itself, and keeps every weight
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 16:21 and 16:23 Pacific (see the definition file). Builds on Part 8 of this
 packet (the mirror read in a uniform frame, the glass coin), the tube form (APFOne.TubeForm) and row 492's world
 steps.
status: PROVED from the definitions named; no input is used. Research, under record 196.
statement: in words. "The same rule" means the same coin (the relay) and the same links.
 1. The mirror keeps every weight. Part 8's mirror (the uniform frame) and the mirror here (parts exchanged, a
    turn at each place) keep each number's weight; each exchanges the weights of the two sides. So the weight a
    word leaves at a place is the weight the mirrored word leaves at the inverted place.
 2. Through any links, the mirror about any point, with any turn at each place, carries a tick along an axis to the
    tick along the same axis, with the same coin, through the links seen in it. It carries a making to a making at
    the inverted place on the other side, and each knock to a knock. So it carries every word of the world to the
    mirrored word through the links seen in it.
 3. With no links, the mirror about the origin with the staggered turn sees no links: the world with no links is
    carried to itself.
 4. Under the tube form, the mirror about (1/2, 1/2, 0), the centre of a square that carries flux, with the tube
    form's turn, sees the tube form itself. So the tube form's world is carried to itself, word for word.
 5. Taken twice, that mirror is three common knocks; with no links, the staggered mirror taken twice is nothing.
    So each can be undone.
 6. So the glass coin's world of Part 8 (hand reversed) with no links is the relay's world (hand as named) with no
    links, read through a map at each place that keeps every weight.
note: What it shows. Part 8 read the mirror in one frame used at every place, and saw the other hand (the glass
 coin). Here the same inversion, read with the parts exchanged and a quarter-turn count that grows by one per step,
 shows the world's own coin and the world's own links: the mirror image of the world obeys the same rule, under no
 links and under the tube form. The tube form keeps its flux under this inversion, as a magnetic field is kept by
 a reflection of space; what turns it over is row 497's conjugation, which Part 2's time reversal includes, as time
 reversal turns a magnetic field over. So which hand the coin shows under P depends on the frame
 at each place, not on the world: the hand of B32 is no physical bit. That is the author's line of 15:58 ("The
 mirror is the same world") proved for these links, not read. What it does not show: that every link pattern is
 its own mirror image (a single nudged link generally is not; the rule is mirror-symmetric, a particular pattern
 of links need not be); that the time reversal of Part 7 is likewise a matter of frame; anything about the
 occupant, the dictionary or the inputs. In physics the weak force tells left from right; the rule here does not,
 so it is not the source of that. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMirrorAsASymmetryInversionAboutAPointThePartsExchangedATurnAtEachPlaceLinksAndStepsSeenInItTheTubeFormsTurnAndSideWeights
import Theorems.Thm_APFSib_the_arrow_is_the_makings_and_the_mirror_is_the_world_of_the_other_hand_with_the_same_arrow_a_word_is_undone_exactly_when_it_has_no_making

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFOne.TickRule APFOne.AWaysCarrying

/-! ### 1. The mirror keeps every weight -/

theorem weight_iTurn (q : Num4) : weight (iTurn q) = weight q := by
  rw [iTurn_apply]; simp only [weight]; ring

theorem weight_iPow (n : ZMod 4) (q : Num4) : weight (iPow n q) = weight q := by
  have h : ∀ (m : ℕ) (q : Num4), weight (iTurn^[m] q) = weight q := by
    intro m
    induction m with
    | zero => intro q; rfl
    | succ m ih => intro q; rw [Function.iterate_succ_apply', weight_iTurn, ih]
  exact h n.val q

theorem weight_swapParts (q : Num4) : weight (swapParts q) = weight q := by
  simp only [weight, swapParts]; ring

theorem weight_frame (q : Num4) : weight (frame q) = weight q := by
  simp only [weight, frame]; ring

theorem sideWeight_iTurn (s : Bool) (q : Num4) : sideWeight s (iTurn q) = sideWeight s q := by
  rw [iTurn_apply]; cases s <;> simp only [sideWeight] <;> ring

theorem sideWeight_iPow (s : Bool) (n : ZMod 4) (q : Num4) : sideWeight s (iPow n q) = sideWeight s q := by
  have h : ∀ (m : ℕ) (q : Num4), sideWeight s (iTurn^[m] q) = sideWeight s q := by
    intro m
    induction m with
    | zero => intro q; rfl
    | succ m ih => intro q; rw [Function.iterate_succ_apply', sideWeight_iTurn, ih]
  exact h n.val q

theorem sideWeight_swapParts (s : Bool) (q : Num4) : sideWeight s (swapParts q) = sideWeight (!s) q := by
  cases s <;> simp only [sideWeight, swapParts, Bool.not_true, Bool.not_false]

theorem sideWeight_frame (s : Bool) (q : Num4) : sideWeight s (frame q) = sideWeight (!s) q := by
  cases s
  · simp only [sideWeight, frame, Bool.not_false]
    ring
  · simp only [sideWeight, frame, Bool.not_true]

/-- Part 8's mirror keeps every weight, and exchanges the weights of the two sides. -/
theorem the_uniform_mirror_keeps_every_weight (ψ : V3 → Num4) (p : V3) (s : Bool) :
    weight (mirrorF ψ p) = weight (ψ (invert p)) ∧ sideWeight s (mirrorF ψ p) = sideWeight (!s) (ψ (invert p)) :=
  ⟨weight_frame _, sideWeight_frame _ _⟩

/-- So the weight a word leaves at a place is the weight the mirrored word leaves at the inverted place, side for
side with the sides exchanged. -/
theorem the_uniform_mirror_keeps_the_weight_of_every_word (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep)
    (ψ : V3 → Num4) (p : V3) (s : Bool) :
    weight (runWith glassCoin (mirrorL L) (l.map mirrorStep) (mirrorF ψ) p) = weight (runW L l ψ (invert p)) ∧
      sideWeight s (runWith glassCoin (mirrorL L) (l.map mirrorStep) (mirrorF ψ) p) =
        sideWeight (!s) (runW L l ψ (invert p)) := by
  rw [← the_mirror_carries_every_word]
  exact the_uniform_mirror_keeps_every_weight _ p s

/-- The mirror with a turn at each place keeps every weight, and exchanges the weights of the two sides. -/
theorem the_mirror_with_a_turn_keeps_every_weight (c : V3) (h : V3 → ZMod 4) (ψ : V3 → Num4) (p : V3) (s : Bool) :
    weight (parityF c h ψ p) = weight (ψ (invertAbout c p)) ∧
      sideWeight s (parityF c h ψ p) = sideWeight (!s) (ψ (invertAbout c p)) := by
  simp only [parityF]
  exact ⟨by rw [weight_iPow, weight_swapParts], by rw [sideWeight_iPow, sideWeight_swapParts]⟩

/-! ### 2. The mirror with a turn at each place, through any links -/

theorem invertAbout_invertAbout (c p : V3) : invertAbout c (invertAbout c p) = p := by
  ext <;> simp [invertAbout]

theorem invertAbout_behind (c : V3) (k : Fin 3) (p : V3) :
    invertAbout c (behind k p) = ahead k (invertAbout c p) := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · show invertAbout c (behind 0 p) = ahead 0 (invertAbout c p)
    ext <;> simp [invertAbout, behind, ahead]
    omega
  · show invertAbout c (behind 1 p) = ahead 1 (invertAbout c p)
    ext <;> simp [invertAbout, behind, ahead]
    omega
  · show invertAbout c (behind 2 p) = ahead 2 (invertAbout c p)
    ext <;> simp [invertAbout, behind, ahead]
    omega
  · omega

theorem invertAbout_ahead (c : V3) (k : Fin 3) (p : V3) :
    invertAbout c (ahead k p) = behind k (invertAbout c p) := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · show invertAbout c (ahead 0 p) = behind 0 (invertAbout c p)
    ext <;> simp [invertAbout, behind, ahead]
    omega
  · show invertAbout c (ahead 1 p) = behind 1 (invertAbout c p)
    ext <;> simp [invertAbout, behind, ahead]
    omega
  · show invertAbout c (ahead 2 p) = behind 2 (invertAbout c p)
    ext <;> simp [invertAbout, behind, ahead]
    omega
  · omega

theorem swapParts_trueFrom (a b : Num4) : swapParts (trueFrom a b) = trueFrom (swapParts b) (swapParts a) := by
  simp only [swapParts, trueFrom]

theorem trueFrom_trueFrom (a b c d : Num4) : trueFrom (trueFrom a b) (trueFrom c d) = trueFrom a d := rfl

theorem swapParts_iPow (n : ZMod 4) (q : Num4) : swapParts (iPow n q) = iPow n (swapParts q) :=
  iPow_comm swapParts swapParts_iTurn n q

theorem relay_with_iTurn (q : Num4) : relay (iTurn q) = iTurn (relay q) := by
  rw [iTurn_apply, iTurn_apply]; simp only [relay]; ext <;> simp <;> ring

theorem relay_iPow (n : ZMod 4) (q : Num4) : relay (iPow n q) = iPow n (relay q) :=
  iPow_comm relay relay_with_iTurn n q

/-- The relay with its parts exchanged before and after is the relay with the part along the axis turned back a
quarter and the part against it turned on a quarter: a quarter turn back on every link. -/
theorem swapParts_relay (q : Num4) :
    swapParts (relay q) = trueFrom (iPow 3 (relay (swapParts q))) (iPow 1 (relay (swapParts q))) := by
  show swapParts (relay q) = trueFrom (iTurn (iTurn (iTurn (relay (swapParts q))))) (iTurn (relay (swapParts q)))
  simp only [iTurn_apply]
  ext <;> simp [swapParts, relay, trueFrom] <;> ring

/-- Through any links, the mirror about any point, with any turn at each place, carries a tick along an axis to the
tick along the same axis, with the same coin, through the links seen in it. -/
theorem the_mirror_with_a_turn_carries_a_tick (c : V3) (h : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) (k : Fin 3)
    (ψ : V3 → Num4) :
    parityF c h (tickThrough k (L k) ψ) = tickThrough k (parityL c h L k) (parityF c h ψ) := by
  funext p
  simp only [parityF, parityL, tickThrough, invertAbout_behind, invertAbout_ahead, ahead_behind]
  rw [swapParts_trueFrom, swapParts_iPow, swapParts_iPow, swapParts_relay, swapParts_relay, relay_iPow,
    relay_iPow]
  simp only [iPow_trueFrom, trueFrom_trueFrom, ← iPow_add]
  have h4 : (4 : ZMod 4) = 0 := by decide
  congr 2
  · linear_combination h4
  · ring

/-- A making at q on a side, seen in the mirror with a turn, is a making at the inverted place on the other side. -/
theorem the_mirror_with_a_turn_carries_a_making (c : V3) (h : V3 → ZMod 4) (q : V3) (s : Bool) (ψ : V3 → Num4) :
    parityF c h (makeW q s ψ) = makeW (invertAbout c q) (!s) (parityF c h ψ) := by
  funext p
  by_cases hp : p = invertAbout c q
  · subst hp
    simp only [parityF, makeW, onlyAt, invertAbout_invertAbout, if_true]
    have e1 : swapParts (partOn s (ψ q)) = partOn (!s) (swapParts (ψ q)) := by
      cases s <;> simp [partOn, swapParts]
    have e2 : ∀ (n : ZMod 4) (v : Num4), iPow n (partOn (!s) v) = partOn (!s) (iPow n v) := by
      intro n v
      refine (iPow_comm (partOn (!s)) (fun w => ?_) n v).symm
      rw [iTurn_apply, iTurn_apply]
      cases s <;> simp [partOn]
    rw [e1, e2]
  · have h' : invertAbout c p ≠ q := fun e => hp (by rw [← e, invertAbout_invertAbout])
    simp only [parityF, makeW, onlyAt, if_neg h', if_neg hp]
    rw [show swapParts ⟨0, 0, 0, 0⟩ = (⟨0, 0, 0, 0⟩ : Num4) from rfl, iPow_zero_num]

/-- The common knock, seen in the mirror with a turn, is the common knock. -/
theorem the_mirror_with_a_turn_carries_the_common_knock (c : V3) (h : V3 → ZMod 4) (ψ : V3 → Num4) :
    parityF c h (fun p => iTurn (ψ p)) = fun p => iTurn (parityF c h ψ p) := by
  funext p
  simp only [parityF, swapParts_iTurn]
  exact (iPow_comm iTurn (fun _ => rfl) _ _).symm

/-- The occupant's knock at q, seen in the mirror with a turn, is its knock at the inverted place. -/
theorem the_mirror_with_a_turn_carries_the_occupants_knock (c : V3) (h : V3 → ZMod 4) (q : V3) (ψ : V3 → Num4) :
    parityF c h (knockAtW q ψ) = knockAtW (invertAbout c q) (parityF c h ψ) := by
  funext p
  simp only [parityF, knockAtW]
  have e : ((invertAbout c p).x = q.x ∧ (invertAbout c p).y = q.y ∧ (invertAbout c p).z = q.z) ↔
      (p.x = (invertAbout c q).x ∧ p.y = (invertAbout c q).y ∧ p.z = (invertAbout c q).z) := by
    simp only [invertAbout]
    omega
  by_cases hq : (invertAbout c p).x = q.x ∧ (invertAbout c p).y = q.y ∧ (invertAbout c p).z = q.z
  · rw [if_pos hq, if_pos (e.1 hq), swapParts_iTurn]
    exact (iPow_comm iTurn (fun _ => rfl) _ _).symm
  · rw [if_neg hq, if_neg (fun h' => hq (e.2 h'))]

/-- So the mirror with a turn carries every word of the world to the mirrored word, with the same coin, through the
links seen in it. -/
theorem the_mirror_with_a_turn_carries_every_word (c : V3) (h : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) :
    ∀ (l : List WorldStep) (ψ : V3 → Num4),
      parityF c h (runW L l ψ) = runW (parityL c h L) (l.map (parityStep c)) (parityF c h ψ) := by
  intro l
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    cases st with
    | tick k =>
      simp only [runW, List.map_cons, parityStep]
      rw [ih, the_mirror_with_a_turn_carries_a_tick]
    | make q s =>
      simp only [runW, List.map_cons, parityStep]
      rw [ih, the_mirror_with_a_turn_carries_a_making]
    | knock =>
      simp only [runW, List.map_cons, parityStep]
      rw [ih, the_mirror_with_a_turn_carries_the_common_knock]
    | knockAt q =>
      simp only [runW, List.map_cons, parityStep]
      rw [ih, the_mirror_with_a_turn_carries_the_occupants_knock]

/-! ### 3. and 4. With no links, and under the tube form, the mirror sees the same links -/

/-- With no links, the mirror about the origin with the staggered turn sees no links. -/
theorem with_no_links_the_staggered_mirror_sees_no_links :
    parityL ⟨0, 0, 0⟩ stagger (fun _ _ => 0) = fun _ _ => 0 := by
  funext k q
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · show stagger (ahead 0 q) - stagger q - 1 - 0 = 0
    simp only [stagger, ahead]; push_cast; ring
  · show stagger (ahead 1 q) - stagger q - 1 - 0 = 0
    simp only [stagger, ahead]; push_cast; ring
  · show stagger (ahead 2 q) - stagger q - 1 - 0 = 0
    simp only [stagger, ahead]; push_cast; ring
  · omega

theorem cast_eq_of_int_eq {a b : ℤ} (h : a = b) : ((a : ℤ) : ZMod 4) = ((b : ℤ) : ZMod 4) := by rw [h]

/-- Under the tube form, the mirror about the centre of a square that carries flux, with the tube form's turn, sees
the tube form itself. -/
theorem under_the_tube_form_the_mirror_sees_the_tube_form :
    parityL tubeCentre tubeStagger APFOne.TubeForm.tubeFormLinks = APFOne.TubeForm.tubeFormLinks := by
  funext k q
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · show tubeStagger (ahead 0 q) - tubeStagger q - 1 -
        APFOne.TubeForm.tubeFormLinks 0 (invertAbout tubeCentre (ahead 0 q)) = APFOne.TubeForm.tubeFormLinks 0 q
    have e : tubeStagger (ahead 0 q) - tubeStagger q - 1 = 0 := by
      simp only [tubeStagger, ahead]; push_cast; ring
    simp [APFOne.TubeForm.tubeFormLinks, e]
  · show tubeStagger (ahead 1 q) - tubeStagger q - 1 -
        APFOne.TubeForm.tubeFormLinks 1 (invertAbout tubeCentre (ahead 1 q)) = APFOne.TubeForm.tubeFormLinks 1 q
    simp only [APFOne.TubeForm.tubeFormLinks, tubeStagger, ahead, invertAbout, tubeCentre, true_and]
    by_cases hy : q.y % 2 = 0
    · have hy' : (1 - (q.y + 1)) % 2 = 0 := by omega
      rw [if_pos hy', if_pos hy]
      have key : (q.x + (q.y + 1) + q.z + (q.y + 1 + 1) / 2) - (q.x + q.y + q.z + (q.y + 1) / 2) - 1 -
          (1 - q.x + 1) / 2 = (q.x + 1) / 2 := by omega
      have := cast_eq_of_int_eq key
      push_cast at this ⊢
      linear_combination this
    · have hy' : ¬ (1 - (q.y + 1)) % 2 = 0 := by omega
      rw [if_neg hy', if_neg hy]
      have key : (q.x + (q.y + 1) + q.z + (q.y + 1 + 1) / 2) - (q.x + q.y + q.z + (q.y + 1) / 2) - 1 = 0 := by
        omega
      have := cast_eq_of_int_eq key
      push_cast at this ⊢
      linear_combination this
  · show tubeStagger (ahead 2 q) - tubeStagger q - 1 -
        APFOne.TubeForm.tubeFormLinks 2 (invertAbout tubeCentre (ahead 2 q)) = APFOne.TubeForm.tubeFormLinks 2 q
    have e : tubeStagger (ahead 2 q) - tubeStagger q - 1 = 0 := by
      simp only [tubeStagger, ahead]; push_cast; ring
    simp [APFOne.TubeForm.tubeFormLinks, e]
  · omega

/-- So under the tube form the mirror carries every word of the world to the mirrored word, with the same coin and
the same links. -/
theorem under_the_tube_form_the_mirror_carries_the_world_to_itself (l : List WorldStep) (ψ : V3 → Num4) :
    parityF tubeCentre tubeStagger (runW APFOne.TubeForm.tubeFormLinks l ψ) =
      runW APFOne.TubeForm.tubeFormLinks (l.map (parityStep tubeCentre)) (parityF tubeCentre tubeStagger ψ) := by
  rw [the_mirror_with_a_turn_carries_every_word, under_the_tube_form_the_mirror_sees_the_tube_form]

/-- And with no links the staggered mirror carries every word of the world with no links to the mirrored word. -/
theorem with_no_links_the_mirror_carries_the_world_to_itself (l : List WorldStep) (ψ : V3 → Num4) :
    parityF ⟨0, 0, 0⟩ stagger (runW (fun _ _ => 0) l ψ) =
      runW (fun _ _ => 0) (l.map (parityStep ⟨0, 0, 0⟩)) (parityF ⟨0, 0, 0⟩ stagger ψ) := by
  rw [the_mirror_with_a_turn_carries_every_word, with_no_links_the_staggered_mirror_sees_no_links]

/-! ### 5. Each mirror can be undone -/

theorem swapParts_swapParts (q : Num4) : swapParts (swapParts q) = q := rfl

theorem the_mirror_with_a_turn_taken_twice (c : V3) (h : V3 → ZMod 4) (ψ : V3 → Num4) :
    parityF c h (parityF c h ψ) = fun p => iPow (h p + h (invertAbout c p)) (ψ p) := by
  funext p
  simp only [parityF, invertAbout_invertAbout, swapParts_iPow, swapParts_swapParts, iPow_add]

theorem the_staggered_turns_cancel (p : V3) : stagger p + stagger (invertAbout ⟨0, 0, 0⟩ p) = 0 := by
  simp only [stagger, invertAbout]; push_cast; ring

theorem the_tube_forms_turns_add_to_three (p : V3) :
    tubeStagger p + tubeStagger (invertAbout tubeCentre p) = 3 := by
  simp only [tubeStagger, invertAbout, tubeCentre]
  have key : (p.x + p.y + p.z + (p.y + 1) / 2) + ((1 - p.x) + (1 - p.y) + (0 - p.z) + (1 - p.y + 1) / 2) = 3 := by
    omega
  have := cast_eq_of_int_eq key
  push_cast at this ⊢
  linear_combination this

/-- With no links, the staggered mirror taken twice is nothing. -/
theorem the_staggered_mirror_taken_twice_is_nothing (ψ : V3 → Num4) :
    parityF ⟨0, 0, 0⟩ stagger (parityF ⟨0, 0, 0⟩ stagger ψ) = ψ := by
  rw [the_mirror_with_a_turn_taken_twice]
  funext p
  rw [the_staggered_turns_cancel, iPow_zero]

/-- Under the tube form, the mirror taken twice is three common knocks. -/
theorem the_tube_forms_mirror_taken_twice_is_three_knocks (ψ : V3 → Num4) :
    parityF tubeCentre tubeStagger (parityF tubeCentre tubeStagger ψ) = fun p => iTurn (iTurn (iTurn (ψ p))) := by
  rw [the_mirror_with_a_turn_taken_twice]
  funext p
  rw [the_tube_forms_turns_add_to_three]
  rfl

/-! ### 6. The hand is a frame -/

theorem invertAbout_origin (p : V3) : invertAbout ⟨0, 0, 0⟩ p = invert p := by
  ext <;> simp [invert, invertAbout]

/-- The map at each place keeps every weight. -/
theorem handFrame_keeps_every_weight (χ : V3 → Num4) (p : V3) : weight (handFrame χ p) = weight (χ p) := by
  simp only [handFrame, weight_iPow, weight_swapParts, weight_iTurn, weight_frame]

/-- Part 8's reading of the mirror, read through the map at each place, is the staggered mirror. -/
theorem handFrame_mirrorF (φ : V3 → Num4) : handFrame (mirrorF φ) = parityF ⟨0, 0, 0⟩ stagger φ := by
  funext p
  simp only [handFrame, mirrorF, parityF, frame_frame, iTurn_four, invertAbout_origin]

/-- The glass coin's world of Part 8 with no links is the relay's world with no links, read through a map at each
place that keeps every weight. The glass coin meets P with the hand reversed; the relay meets it as named. -/
theorem the_hand_is_a_frame (k : Fin 3) (χ : V3 → Num4) :
    handFrame (tickCoin glassCoin k (fun _ => 0) χ) = tickThrough k (fun _ => 0) (handFrame χ) := by
  set back : V3 → Num4 := fun p => iTurn (iTurn (iTurn (mirrorF χ p))) with hb
  have h1 : mirrorF back = χ := by
    funext p
    simp only [hb, mirrorF, frame_iTurn, invert_invert, frame_frame, iTurn_four]
  have hc := the_mirror_carries_a_tick (fun _ _ => 0) k back
  have hp := the_mirror_with_a_turn_carries_a_tick ⟨0, 0, 0⟩ stagger (fun _ _ => 0) k back
  rw [with_no_links_the_staggered_mirror_sees_no_links] at hp
  beta_reduce at hc hp
  have hL : (fun p => mirrorL (fun _ _ => (0 : ZMod 4)) k p) = fun _ => 0 := by
    funext p; simp [mirrorL]
  have hL' : mirrorL (fun _ _ => (0 : ZMod 4)) k = fun _ => 0 := hL
  rw [hL', h1] at hc
  rw [← hc, handFrame_mirrorF, hp, ← handFrame_mirrorF, h1]

/-! ### 7. Together -/

/-- The mirror is a symmetry. Under the tube form (and with no links), inversion about the centre of a square that
carries flux, with a turn at each place, carries every word of the world to the mirrored word with the same coin
and the same links; it keeps every weight, the sides exchanged; and it can be undone. The glass coin's reading of
the same inversion (Part 8, hand reversed) is this one read through a map at each place. -/
theorem the_mirror_is_a_symmetry :
    (∀ (l : List WorldStep) (ψ : V3 → Num4),
      parityF tubeCentre tubeStagger (runW APFOne.TubeForm.tubeFormLinks l ψ) =
        runW APFOne.TubeForm.tubeFormLinks (l.map (parityStep tubeCentre)) (parityF tubeCentre tubeStagger ψ)) ∧
      (∀ (ψ : V3 → Num4) (p : V3) (s : Bool),
        weight (parityF tubeCentre tubeStagger ψ p) = weight (ψ (invertAbout tubeCentre p)) ∧
          sideWeight s (parityF tubeCentre tubeStagger ψ p) = sideWeight (!s) (ψ (invertAbout tubeCentre p))) ∧
      (∀ ψ : V3 → Num4, parityF tubeCentre tubeStagger (parityF tubeCentre tubeStagger ψ) =
        fun p => iTurn (iTurn (iTurn (ψ p)))) ∧
      (∀ (l : List WorldStep) (ψ : V3 → Num4),
        parityF ⟨0, 0, 0⟩ stagger (runW (fun _ _ => 0) l ψ) =
          runW (fun _ _ => 0) (l.map (parityStep ⟨0, 0, 0⟩)) (parityF ⟨0, 0, 0⟩ stagger ψ)) ∧
      (∀ (k : Fin 3) (χ : V3 → Num4),
        handFrame (tickCoin glassCoin k (fun _ => 0) χ) = tickThrough k (fun _ => 0) (handFrame χ)) ∧
      PNamed relay ∧ PReversed glassCoin :=
  ⟨under_the_tube_form_the_mirror_carries_the_world_to_itself,
    fun ψ p s => the_mirror_with_a_turn_keeps_every_weight tubeCentre tubeStagger ψ p s,
    the_tube_forms_mirror_taken_twice_is_three_knocks, with_no_links_the_mirror_carries_the_world_to_itself,
    the_hand_is_a_frame, the_relay_meets_P_with_the_hand_as_named, the_glass_coin_meets_P_with_the_hand_reversed⟩

end APFSib.Undoing
