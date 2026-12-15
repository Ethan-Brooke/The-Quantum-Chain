/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_the_arrow_is_the_makings_and_the_mirror_is_the_world_of_the_other_hand_with_the_same_arrow_a_word_is_undone_exactly_when_it_has_no_making
title: The arrow is the makings, and the mirror is the world of the other hand with the same arrow: a word of the
 world is undone by a map exactly when it has no making
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 15:54 and 15:58 Pacific (see the definition file). Builds on Part 7 of this
 packet (the hand is the arrow's chirality), B32 (row 1587), P (record 209, rows 1581 and 1582), row 492's world steps
 and Part 1's frame.
status: PROVED from the definitions named; no input is used. Research, under record 196.
statement: in words. A word is a list of the world's own steps (row 492): ticks through links, makings, the common
 knock, the occupant's knock. "Undone by a map" means some map of fields takes the word's result back to its start,
 for every start.
 1. A making reads one place. So it sends two different fields to one, and no map undoes it.
 2. Every other step is undone by a map: a tick by its walk back up to doubling (Part 1), and its walk back by it
    the same way; a knock of either kind by three more of it. So a word with no making sends two different fields to
    two different fields, and some map undoes it.
 3. A word with a making sends two different fields to one, whatever comes before or after it: the steps before its
    first making are undone from the far side up to doubling, so two fields can be fed in that meet at the making's
    place and part elsewhere. So no map undoes it.
 4. Together: a word of the world is undone by some map exactly when it has no making. The arrow is the makings.
 5. The mirror. Read the world at the inverted place (every axis turned back) in Part 1's frame. A tick along an
    axis through any links becomes a tick along the same axis, through the links seen in the mirror, with the glass
    coin; a making at q on a side becomes a making at the inverted place on the other side; a knock of either kind
    stays a knock. So every word of the world, read in the mirror, is the mirrored word run forward in the mirrored
    world, step for step, in the same order. Exactly, with no doubling and no reading at the ends.
 6. The mirror taken twice is the common knock; on links and words it is nothing.
 7. The mirror keeps the arrow: a mirrored word has a making exactly when the word has, and in the mirrored world a
    word is undone by some map exactly when it has no making.
 8. The glass coin meets P with the hand reversed, not as named. The relay meets P as named, not reversed (Part 7).
note: What it shows. Part 7 found the hand tied to the arrow: the world run backward, seen through a half turn, is
 the world of the other hand. Two things were left: which arrow, and the one bit that the mirror might carry. Here
 the arrow is derived from the world's own steps: only makings cannot be undone, and any history with a making
 cannot be undone, so the direction of time is the direction in which makings are made. And the mirror is derived
 to be the world of the other hand with the same arrow: every word, in the same order, makings to makings. So the
 hand flips under the time reversal with space turned (Part 7) and under the mirror with time kept (5 to 8), and is
 fixed once the arrow and the orientation of space are. The author's line of 15:58, "The mirror is the same world",
 reads the mirrored world as our world described from the other orientation; under that line the hand is no
 physical bit and B32 leaves nothing to choose. That reading is the author's (relayed by Sib; not a ruling record),
 not a theorem here. What it does not show: that the glass coin is the mirror coin of row 1587 (it is not; both
 meet P with the hand reversed); that the mirror is the only reversal of space that carries the world (Part 6
 found none among exchanges with no frame turned, and none that turns some axes back and keeps another); anything
 about the occupant's reading or the dictionary. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMirrorAndTheMakingsTheInversionOfSpaceInTheFrameLinksAndStepsSeenInItTheGlassCoinARunWithAnyCoinAndAWordWithNoMaking
import Theorems.Thm_APFSib_the_hand_is_the_arrows_chirality_the_world_run_backward_seen_through_a_half_turn_is_the_world_of_the_other_hand_in_the_grids_own_order

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFOne.TickRule APFOne.AWaysCarrying

/-! ### 1. A making reads one place, and no map undoes it -/

theorem ahead_ne_self (q : V3) : ahead 0 q ≠ q := by
  intro h
  have := congrArg V3.x h
  simp [ahead] at this

/-- A making reads one place. -/
theorem a_making_reads_one_place (q : V3) (s : Bool) (ψ φ : V3 → Num4) (h : ψ q = φ q) :
    makeW q s ψ = makeW q s φ := by
  simp only [makeW, h]

/-- So it sends two different fields to one: the nought field, and the unit held at the next place. -/
theorem a_making_sends_two_fields_to_one (q : V3) (s : Bool) :
    (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) ≠ onlyAt (ahead 0 q) ⟨1, 0, 0, 0⟩ ∧
      makeW q s (fun _ => ⟨0, 0, 0, 0⟩) = makeW q s (onlyAt (ahead 0 q) ⟨1, 0, 0, 0⟩) := by
  refine ⟨fun h => ?_, a_making_reads_one_place q s _ _ ?_⟩
  · have := congrArg Num4.r (congrFun h (ahead 0 q))
    simp [onlyAt] at this
  · simp [onlyAt, (ahead_ne_self q).symm]

/-- No map undoes a making. -/
theorem no_map_undoes_a_making (q : V3) (s : Bool) :
    ¬ ∃ un : (V3 → Num4) → V3 → Num4, ∀ ψ, un (makeW q s ψ) = ψ := by
  rintro ⟨un, hU⟩
  obtain ⟨hne, heq⟩ := a_making_sends_two_fields_to_one q s
  exact hne ((hU _).symm.trans ((congrArg un heq).trans (hU _)))

/-! ### 2. Every other step is undone -/

theorem stepThrough_stepBack (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    stepThrough k lnk (stepBack k lnk ψ) = ψ := by
  funext p
  simp only [stepThrough, stepBack]
  rw [ahead_behind, behind_ahead, iPow_trueFrom, iPow_trueFrom, ← iPow_add, ← iPow_add, ← iPow_add,
    ← iPow_add, neg_add_cancel, add_neg_cancel, iPow_zero]
  simp only [trueFrom]

theorem stepThrough_twice (k : Fin 3) (lnk : V3 → ZMod 4) (χ : V3 → Num4) :
    stepThrough k lnk (atEach twice χ) = atEach twice (stepThrough k lnk χ) := by
  funext p
  simp only [stepThrough, atEach]
  rw [← iPow_comm twice twice_iTurn, ← iPow_comm twice twice_iTurn, twice_trueFrom]

theorem tickThrough_twice (k : Fin 3) (lnk : V3 → ZMod 4) (χ : V3 → Num4) :
    tickThrough k lnk (atEach twice χ) = atEach twice (tickThrough k lnk χ) := by
  have e : atEach relay (atEach twice χ) = atEach twice (atEach relay χ) := by
    funext p; simp only [atEach]; exact relay_twice _
  rw [tickThrough_eq_step, tickThrough_eq_step, e, stepThrough_twice]

/-- A tick after its walk back is twice the field: the walk back undoes the tick from the far side as well. -/
theorem a_tick_after_its_walk_back_is_twice_the_field (k : Fin 3) (lnk : V3 → ZMod 4) (φ : V3 → Num4) :
    tickThrough k lnk (tickBack k lnk φ) = atEach twice φ := by
  have e : atEach relay (tickBack k lnk φ) = atEach twice (stepBack k lnk φ) := by
    funext p; simp only [tickBack, atEach]; exact relay_relayBack _
  rw [tickThrough_eq_step, e, stepThrough_twice, stepThrough_stepBack]

theorem iTurn_four (q : Num4) : iTurn (iTurn (iTurn (iTurn q))) = q := by
  simp only [iTurn_apply]
  ext <;> simp

theorem knockAtW_four (q : V3) (ψ : V3 → Num4) : knockAtW q (knockAtW q (knockAtW q (knockAtW q ψ))) = ψ := by
  funext p
  by_cases h : p.x = q.x ∧ p.y = q.y ∧ p.z = q.z
  · simp only [knockAtW, if_pos h, iTurn_four]
  · simp only [knockAtW, if_neg h]

theorem makeW_twice (q : V3) (s : Bool) (χ : V3 → Num4) :
    makeW q s (atEach twice χ) = atEach twice (makeW q s χ) := by
  funext p
  by_cases h : p = q
  · subst h
    cases s <;> simp [makeW, onlyAt, atEach, partOn, twice]
  · simp [makeW, onlyAt, atEach, h, twice]

theorem knockAtW_twice (q : V3) (χ : V3 → Num4) :
    knockAtW q (atEach twice χ) = atEach twice (knockAtW q χ) := by
  funext p
  by_cases h : p.x = q.x ∧ p.y = q.y ∧ p.z = q.z
  · simp only [knockAtW, atEach, if_pos h, twice_iTurn]
  · simp only [knockAtW, atEach, if_neg h]

/-- Every word of the world goes with doubling. -/
theorem runW_twice (L : Fin 3 → V3 → ZMod 4) :
    ∀ (l : List WorldStep) (χ : V3 → Num4), runW L l (atEach twice χ) = atEach twice (runW L l χ) := by
  intro l
  induction l with
  | nil => intro χ; rfl
  | cons st l ih =>
    intro χ
    cases st with
    | tick k => simp only [runW]; rw [tickThrough_twice, ih]
    | make q s => simp only [runW]; rw [makeW_twice, ih]
    | knock =>
      simp only [runW]
      have e : (fun p => iTurn (atEach twice χ p)) = atEach twice (fun p => iTurn (χ p)) := by
        funext p; simp only [atEach]; exact (twice_iTurn _).symm
      rw [e, ih]
    | knockAt q => simp only [runW]; rw [knockAtW_twice, ih]

theorem runW_twice_iterate (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (m : ℕ) :
    ∀ χ : V3 → Num4, runW L l (atEach (twice^[m]) χ) = atEach (twice^[m]) (runW L l χ) := by
  induction m with
  | zero => intro χ; rfl
  | succ m ih =>
    intro χ
    have e : ∀ ψ : V3 → Num4, atEach (twice^[m + 1]) ψ = atEach (twice^[m]) (atEach twice ψ) := by
      intro ψ; funext p; simp only [atEach, Function.iterate_succ_apply]
    rw [e, ih, runW_twice, e]

theorem runW_append (L : Fin 3 → V3 → ZMod 4) :
    ∀ (a b : List WorldStep) (ψ : V3 → Num4), runW L (a ++ b) ψ = runW L b (runW L a ψ) := by
  intro a
  induction a with
  | nil => intro b ψ; rfl
  | cons st a ih => intro b ψ; cases st <;> exact ih b _

theorem makingFree_cons {st : WorldStep} {l : List WorldStep} (hst : ∀ q s, st ≠ WorldStep.make q s)
    (hl : MakingFree l) : MakingFree (st :: l) := by
  intro st' h q s
  rcases List.mem_cons.1 h with rfl | h
  · exact hst q s
  · exact hl st' h q s

theorem makingFree_tail {st : WorldStep} {l : List WorldStep} (h : MakingFree (st :: l)) : MakingFree l :=
  fun st' h' => h st' (List.mem_cons_of_mem _ h')

theorem makingFree_head {st : WorldStep} {l : List WorldStep} (h : MakingFree (st :: l)) :
    ∀ q s, st ≠ WorldStep.make q s :=
  h st List.mem_cons_self

/-- A word with no making sends two different fields to two different fields. -/
theorem a_word_with_no_making_keeps_fields_apart (L : Fin 3 → V3 → ZMod 4) :
    ∀ l : List WorldStep, MakingFree l → Function.Injective (runW L l) := by
  intro l
  induction l with
  | nil => intro _ a b h; exact h
  | cons st l ih =>
    intro hf a b h
    have hl := ih (makingFree_tail hf)
    cases st with
    | tick k =>
      have h1 : tickThrough k (L k) a = tickThrough k (L k) b := hl h
      have h2 := congrArg (tickBack k (L k)) h1
      rw [a_tick_walked_back_after_the_tick_is_twice_the_field,
        a_tick_walked_back_after_the_tick_is_twice_the_field] at h2
      funext p
      exact twice_injective (congrFun h2 p)
    | make q s => exact absurd rfl (makingFree_head hf q s)
    | knock =>
      have h1 : (fun p => iTurn (a p)) = (fun p => iTurn (b p)) := hl h
      funext p
      have := congrArg (fun x => iTurn (iTurn (iTurn x))) (congrFun h1 p)
      simpa only [iTurn_four] using this
    | knockAt q =>
      have h1 : knockAtW q a = knockAtW q b := hl h
      have := congrArg (fun φ => knockAtW q (knockAtW q (knockAtW q φ))) h1
      simpa only [knockAtW_four] using this

/-- So some map undoes a word with no making. -/
theorem a_word_with_no_making_is_undone_by_a_map (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep)
    (hf : MakingFree l) : ∃ un : (V3 → Num4) → V3 → Num4, ∀ ψ, un (runW L l ψ) = ψ := by
  have : Nonempty (V3 → Num4) := ⟨fun _ => ⟨0, 0, 0, 0⟩⟩
  exact ⟨Function.invFun (runW L l), Function.leftInverse_invFun (a_word_with_no_making_keeps_fields_apart L l hf)⟩

/-! ### 3. A word with a making is undone by no map -/

/-- A word with no making is undone from the far side up to doubling. -/
theorem a_word_with_no_making_is_undone_from_the_far_side_up_to_doubling (L : Fin 3 → V3 → ZMod 4) :
    ∀ l : List WorldStep, MakingFree l →
      ∃ (h : (V3 → Num4) → V3 → Num4) (m : ℕ), ∀ χ, runW L l (h χ) = atEach (twice^[m]) χ := by
  intro l
  induction l with
  | nil => intro _; exact ⟨fun χ => χ, 0, fun χ => rfl⟩
  | cons st l ih =>
    intro hf
    obtain ⟨h', m', hh'⟩ := ih (makingFree_tail hf)
    cases st with
    | tick k =>
      refine ⟨fun χ => tickBack k (L k) (h' χ), m' + 1, fun χ => ?_⟩
      simp only [runW]
      rw [a_tick_after_its_walk_back_is_twice_the_field, runW_twice, hh']
      funext p
      simp only [atEach, Function.iterate_succ_apply']
    | make q s => exact absurd rfl (makingFree_head hf q s)
    | knock =>
      refine ⟨fun χ p => iTurn (iTurn (iTurn (h' χ p))), m', fun χ => ?_⟩
      simp only [runW, iTurn_four]
      exact hh' χ
    | knockAt q =>
      refine ⟨fun χ => knockAtW q (knockAtW q (knockAtW q (h' χ))), m', fun χ => ?_⟩
      simp only [runW, knockAtW_four]
      exact hh' χ

/-- A word with a making has a first making: the steps before it have no making. -/
theorem a_word_with_a_making_has_a_first_making :
    ∀ l : List WorldStep, (∃ q s, WorldStep.make q s ∈ l) →
      ∃ (pre : List WorldStep) (q : V3) (s : Bool) (post : List WorldStep),
        l = pre ++ WorldStep.make q s :: post ∧ MakingFree pre := by
  intro l
  induction l with
  | nil => intro ⟨q, s, h⟩; simp at h
  | cons st l ih =>
    intro hm
    have rest : (∀ q s, st ≠ WorldStep.make q s) →
        ∃ (pre : List WorldStep) (q : V3) (s : Bool) (post : List WorldStep),
          st :: l = pre ++ WorldStep.make q s :: post ∧ MakingFree pre := by
      intro hst
      obtain ⟨q, s, h⟩ := hm
      have hl : WorldStep.make q s ∈ l := by
        rcases List.mem_cons.1 h with h1 | h1
        · exact absurd h1.symm (hst q s)
        · exact h1
      obtain ⟨pre, q', s', post, he, hf⟩ := ih ⟨q, s, hl⟩
      exact ⟨st :: pre, q', s', post, by rw [he, List.cons_append], makingFree_cons hst hf⟩
    cases st with
    | make q s => exact ⟨[], q, s, l, rfl, fun _ h => by simp at h⟩
    | tick k => exact rest (fun _ _ h => by cases h)
    | knock => exact rest (fun _ _ h => by cases h)
    | knockAt q => exact rest (fun _ _ h => by cases h)

/-- A word with a making sends two different fields to one, whatever comes before or after it. -/
theorem every_word_with_a_making_sends_two_fields_to_one (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep)
    (hm : ∃ q s, WorldStep.make q s ∈ l) :
    ∃ ψ₁ ψ₂ : V3 → Num4, ψ₁ ≠ ψ₂ ∧ runW L l ψ₁ = runW L l ψ₂ := by
  obtain ⟨pre, q, s, post, rfl, hf⟩ := a_word_with_a_making_has_a_first_making l hm
  obtain ⟨h, m, hh⟩ := a_word_with_no_making_is_undone_from_the_far_side_up_to_doubling L pre hf
  refine ⟨h (fun _ => ⟨0, 0, 0, 0⟩), h (onlyAt (ahead 0 q) ⟨1, 0, 0, 0⟩), fun he => ?_, ?_⟩
  · have h1 := congrFun (congrArg (runW L pre) he) (ahead 0 q)
    rw [hh, hh] at h1
    simp only [atEach, onlyAt] at h1
    have h2 := Function.Injective.iterate (fun a b (hab : twice a = twice b) => twice_injective hab) m h1
    have := congrArg Num4.r h2
    simp at this
  · rw [runW_append, runW_append]
    simp only [runW]
    rw [hh, hh]
    congr 1
    apply a_making_reads_one_place
    simp only [atEach, onlyAt, if_neg (ahead_ne_self q).symm]

/-- So no map undoes a word with a making. -/
theorem no_map_undoes_a_word_with_a_making (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep)
    (hm : ∃ q s, WorldStep.make q s ∈ l) : ¬ ∃ un : (V3 → Num4) → V3 → Num4, ∀ ψ, un (runW L l ψ) = ψ := by
  rintro ⟨un, hU⟩
  obtain ⟨ψ₁, ψ₂, hne, heq⟩ := every_word_with_a_making_sends_two_fields_to_one L l hm
  exact hne ((hU _).symm.trans ((congrArg un heq).trans (hU _)))

/-! ### 4. The arrow is the makings -/

/-- A word of the world is undone by some map exactly when it has no making. -/
theorem a_word_is_undone_by_a_map_exactly_when_it_has_no_making (L : Fin 3 → V3 → ZMod 4)
    (l : List WorldStep) : (∃ un : (V3 → Num4) → V3 → Num4, ∀ ψ, un (runW L l ψ) = ψ) ↔ MakingFree l := by
  constructor
  · intro hU st hst q s he
    subst he
    exact no_map_undoes_a_word_with_a_making L l ⟨q, s, hst⟩ hU
  · exact a_word_with_no_making_is_undone_by_a_map L l

/-! ### 5. The mirror -/

theorem invert_invert (p : V3) : invert (invert p) = p := by
  ext <;> simp [invert]

/-- The inversion is every axis turned back (Part 6's reflection with every axis flipped). -/
theorem the_inversion_is_every_axis_turned_back (p : V3) : invert p = reflect (fun _ => true) p := by
  simp [invert, reflect]

theorem invert_behind (k : Fin 3) (p : V3) : invert (behind k p) = ahead k (invert p) := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · show invert (behind 0 p) = ahead 0 (invert p)
    ext <;> simp [invert, behind, ahead]
    omega
  · show invert (behind 1 p) = ahead 1 (invert p)
    ext <;> simp [invert, behind, ahead]
    omega
  · show invert (behind 2 p) = ahead 2 (invert p)
    ext <;> simp [invert, behind, ahead]
    omega
  · omega

theorem invert_ahead (k : Fin 3) (p : V3) : invert (ahead k p) = behind k (invert p) := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · show invert (ahead 0 p) = behind 0 (invert p)
    ext <;> simp [invert, behind, ahead]
    omega
  · show invert (ahead 1 p) = behind 1 (invert p)
    ext <;> simp [invert, behind, ahead]
    omega
  · show invert (ahead 2 p) = behind 2 (invert p)
    ext <;> simp [invert, behind, ahead]
    omega
  · omega

theorem frame_trueFrom (a b : Num4) : frame (trueFrom a b) = trueFrom (frame b) (frame a) := by
  simp only [frame, trueFrom]

theorem frame_iPow (n : ZMod 4) (q : Num4) : frame (iPow n q) = iPow n (frame q) :=
  iPow_comm frame frame_iTurn n q

/-- The glass coin is the relay read in the frame. -/
theorem glassCoin_frame (q : Num4) : glassCoin (frame q) = frame (relay q) := by
  ext <;> simp [glassCoin, frame, relay] <;> ring

/-- A tick along an axis through any links, seen in the mirror, is a tick along the same axis through the links
seen in the mirror, with the glass coin. -/
theorem the_mirror_carries_a_tick (L : Fin 3 → V3 → ZMod 4) (k : Fin 3) (ψ : V3 → Num4) :
    mirrorF (tickThrough k (L k) ψ) = tickCoin glassCoin k (mirrorL L k) (mirrorF ψ) := by
  funext p
  simp only [mirrorF, mirrorL, tickThrough, tickCoin, invert_behind, invert_ahead, behind_ahead, neg_neg,
    glassCoin_frame, frame_trueFrom, frame_iPow]

/-- A making at q on a side, seen in the mirror, is a making at the inverted place on the other side. -/
theorem the_mirror_carries_a_making (q : V3) (s : Bool) (ψ : V3 → Num4) :
    mirrorF (makeW q s ψ) = makeW (invert q) (!s) (mirrorF ψ) := by
  funext p
  by_cases h : p = invert q
  · subst h
    simp only [mirrorF, makeW, onlyAt, invert_invert]
    cases s <;> ext <;> simp [partOn, frame]
  · have h' : invert p ≠ q := fun e => h (by rw [← e, invert_invert])
    simp only [mirrorF, makeW, onlyAt, if_neg h, if_neg h']
    ext <;> simp [frame]

/-- The common knock, seen in the mirror, is the common knock. -/
theorem the_mirror_carries_the_common_knock (ψ : V3 → Num4) :
    mirrorF (fun p => iTurn (ψ p)) = fun p => iTurn (mirrorF ψ p) := by
  funext p
  simp only [mirrorF, frame_iTurn]

/-- The occupant's knock at q, seen in the mirror, is its knock at the inverted place. -/
theorem the_mirror_carries_the_occupants_knock (q : V3) (ψ : V3 → Num4) :
    mirrorF (knockAtW q ψ) = knockAtW (invert q) (mirrorF ψ) := by
  funext p
  simp only [mirrorF, knockAtW]
  have e : ((invert p).x = q.x ∧ (invert p).y = q.y ∧ (invert p).z = q.z) ↔
      (p.x = (invert q).x ∧ p.y = (invert q).y ∧ p.z = (invert q).z) := by
    simp only [invert]
    omega
  by_cases h : (invert p).x = q.x ∧ (invert p).y = q.y ∧ (invert p).z = q.z
  · rw [if_pos h, if_pos (e.1 h), frame_iTurn]
  · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]

/-- Row 492's run is the run with the relay. -/
theorem runW_is_the_run_with_the_relay (L : Fin 3 → V3 → ZMod 4) :
    ∀ (l : List WorldStep) (ψ : V3 → Num4), runW L l ψ = runWith relay L l ψ := by
  intro l
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih => intro ψ; cases st <;> exact ih _

/-- Every word of the world, seen in the mirror, is the mirrored word run forward in the mirrored world: through
the links seen in the mirror, with the glass coin, step for step and in the same order. -/
theorem the_mirror_carries_every_word (L : Fin 3 → V3 → ZMod 4) :
    ∀ (l : List WorldStep) (ψ : V3 → Num4),
      mirrorF (runW L l ψ) = runWith glassCoin (mirrorL L) (l.map mirrorStep) (mirrorF ψ) := by
  intro l
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    cases st with
    | tick k =>
      simp only [runW, List.map_cons, mirrorStep, runWith]
      rw [ih, the_mirror_carries_a_tick]
    | make q s =>
      simp only [runW, List.map_cons, mirrorStep, runWith]
      rw [ih, the_mirror_carries_a_making]
    | knock =>
      simp only [runW, List.map_cons, mirrorStep, runWith]
      rw [ih, the_mirror_carries_the_common_knock]
    | knockAt q =>
      simp only [runW, List.map_cons, mirrorStep, runWith]
      rw [ih, the_mirror_carries_the_occupants_knock]

/-! ### 6. The mirror taken twice -/

theorem frame_frame (q : Num4) : frame (frame q) = iTurn q := by
  rw [iTurn_apply]
  simp only [frame]

/-- The mirror taken twice is the common knock on fields, and nothing on links and on words. -/
theorem the_mirror_taken_twice (L : Fin 3 → V3 → ZMod 4) (ψ : V3 → Num4) (st : WorldStep) :
    mirrorF (mirrorF ψ) = (fun p => iTurn (ψ p)) ∧ mirrorL (mirrorL L) = L ∧ mirrorStep (mirrorStep st) = st := by
  refine ⟨?_, ?_, ?_⟩
  · funext p
    simp only [mirrorF, invert_invert, frame_frame]
  · funext k p
    simp only [mirrorL, invert_behind, invert_invert, behind_ahead, neg_neg]
  · cases st <;> simp [mirrorStep, invert_invert]

/-! ### 7. The mirror keeps the arrow -/

theorem mirrorStep_is_a_making {st : WorldStep} {q : V3} {s : Bool} (h : mirrorStep st = WorldStep.make q s) :
    st = WorldStep.make (invert q) (!s) := by
  cases st with
  | make q' s' =>
    simp only [mirrorStep, WorldStep.make.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [invert_invert]
  | tick k => cases h
  | knock => cases h
  | knockAt q' => cases h

/-- A mirrored word has a making exactly when the word has. -/
theorem the_mirror_keeps_the_makings (l : List WorldStep) : MakingFree (l.map mirrorStep) ↔ MakingFree l := by
  constructor
  · intro h st hst q s he
    subst he
    exact h _ (List.mem_map_of_mem hst) (invert q) (!s) rfl
  · intro h st hst q s he
    obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hst
    exact h st' hst' _ _ (mirrorStep_is_a_making he)

/-- The mirror keeps the arrow: in the mirrored world a word is undone by some map exactly when it has no making. -/
theorem the_mirror_keeps_the_arrow (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) :
    (∃ un : (V3 → Num4) → V3 → Num4, ∀ χ, un (runWith glassCoin (mirrorL L) (l.map mirrorStep) χ) = χ) ↔
      MakingFree (l.map mirrorStep) := by
  rw [the_mirror_keeps_the_makings, ← a_word_is_undone_by_a_map_exactly_when_it_has_no_making L l]
  set back : (V3 → Num4) → V3 → Num4 := fun χ p => iTurn (iTurn (iTurn (mirrorF χ p))) with hback
  have h1 : ∀ χ, mirrorF (back χ) = χ := by
    intro χ; funext p
    simp only [hback, mirrorF, frame_iTurn, invert_invert, frame_frame, iTurn_four]
  have h2 : ∀ ψ, back (mirrorF ψ) = ψ := by
    intro ψ; funext p
    simp only [hback, (the_mirror_taken_twice L ψ WorldStep.knock).1, iTurn_four]
  have hc : ∀ χ, runWith glassCoin (mirrorL L) (l.map mirrorStep) χ = mirrorF (runW L l (back χ)) := by
    intro χ
    rw [the_mirror_carries_every_word, h1]
  constructor
  · rintro ⟨un, hU⟩
    refine ⟨fun φ => back (un (mirrorF φ)), fun ψ => ?_⟩
    have := hU (mirrorF ψ)
    rw [hc, h2] at this
    simp only [this, h2]
  · rintro ⟨un, hU⟩
    refine ⟨fun χ => mirrorF (un (back χ)), fun χ => ?_⟩
    simp only [hc, h2, hU, h1]

/-! ### 8. The glass coin's hand -/

/-- The glass coin meets P with the hand reversed. -/
theorem the_glass_coin_meets_P_with_the_hand_reversed : PReversed glassCoin := by
  refine ⟨fun q => ?_, fun q => ?_⟩ <;> ext <;> simp [glassCoin, farTurn, qmul, unitI, unitJ, unitK] <;> ring

/-- The glass coin does not meet P with the hand as named. -/
theorem the_glass_coin_does_not_meet_P_with_the_hand_as_named : ¬ PNamed glassCoin := by
  intro h
  have := congrArg Num4.r (h.1 ⟨1, 0, 0, 0⟩)
  simp [glassCoin, farTurn, qmul, unitI, unitJ] at this

/-! ### 9. Together -/

/-- The arrow is the makings, and the mirror is the world of the other hand with the same arrow. A word of the
world is undone by some map exactly when it has no making. Every word, seen in the mirror, is the mirrored word run
forward, step for step, in a world whose coin meets P with the hand reversed, where again a word is undone exactly
when it has no making; the world's own coin meets P with the hand as named. -/
theorem the_arrow_is_the_makings_and_the_mirror_is_the_world_of_the_other_hand (L : Fin 3 → V3 → ZMod 4) :
    (∀ l : List WorldStep, (∃ un : (V3 → Num4) → V3 → Num4, ∀ ψ, un (runW L l ψ) = ψ) ↔ MakingFree l) ∧
      (∀ (l : List WorldStep) (ψ : V3 → Num4),
        mirrorF (runW L l ψ) = runWith glassCoin (mirrorL L) (l.map mirrorStep) (mirrorF ψ)) ∧
      (∀ l : List WorldStep,
        (∃ un : (V3 → Num4) → V3 → Num4, ∀ χ, un (runWith glassCoin (mirrorL L) (l.map mirrorStep) χ) = χ) ↔
          MakingFree (l.map mirrorStep)) ∧
      PNamed relay ∧ ¬ PReversed relay ∧ PReversed glassCoin ∧ ¬ PNamed glassCoin :=
  ⟨a_word_is_undone_by_a_map_exactly_when_it_has_no_making L, the_mirror_carries_every_word L,
    the_mirror_keeps_the_arrow L, the_relay_meets_P_with_the_hand_as_named,
    the_relay_does_not_meet_P_with_the_hand_reversed, the_glass_coin_meets_P_with_the_hand_reversed,
    the_glass_coin_does_not_meet_P_with_the_hand_as_named⟩

end APFSib.Undoing
