/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 290, 2026-11-29; not gated, not reviewed)
name: APFOne_in_the_quarter_turn_one_world_a_word_of_n_ticks_of_one_way_runs_its_number_along_its_axes_in_turn_through_its_own_links_and_the_turn_words_are_the_worlds_words
title: In the quarter-turn one world, the word of n ticks of either way always runs, and it leaves that way's number run through that way's own links along its axes in turn, from the axis after its own, and nothing else changed; so the four ticks of the quarter turn, the thirteen of the irrational coin and the five of the quarter coin are the one world's words, and so are the words of the pair's making with them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 07:40 Pacific: "can you make the small proof you mentioned?", the
 lemma named in this seat's MATCHED_READING of 07:24, point (b), on Sib's file of 2026-11-28 23:25
 (APFSib.OneWorldWords). Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong (this pass);
 the quarter-turn one world (actQ, actQO, stepQO); words and their execution (executes_nil, executes_cons,
 executes_append); APFOne.TubeJoint.runFirst and runSecond; the tied grid's mkPair, tick1 and tick2.
status: Theorems about the quarter-turn one world as filed, through any links. Nothing is derived from the inputs.
statement: in words.
 1. (endFirst_snd, endSecond_fst) n ticks of the first way leave the second way's axis as it was, and the other way
    about.
 2. (the_one_worlds_ticks_of_the_first_way, the_one_worlds_ticks_of_the_second_way) For every n, every grid context
    c, every marks context and every state: the one world's word of n ticks of the first way runs from the state
    to exactly one state, which has the same records, the same links of both ways and the same marks, and on the
    joint has the first way's number run, through the first way's own links, along the axes after c's first in
    turn (runFirst over axesFrom c.1 n). The same for the second way, with its own links and axes and runSecond.
 3. (four_axes, five_axes, thirteen_axes) From axis 0, four ticks run along 1, 2, 0, 1, and five along 1, 2, 0, 1,
    2; from axis 1, thirteen run along 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2. These are the lists of Sib's file
    of 23:25, items 4 to 6.
 4. (the_one_worlds_quarter_turn_word) The one world's word of the pair's making at p, four ticks of the first way
    and one tick of the second runs from a state exactly when the pair's mark is open there, and leaves the pair's
    record made, the first way's number made by the pair's mark at p and then run by the four ticks through its own
    links, and then the second way's one tick along the axis after its own through its own links: the composite of
    Sib's the_one_worlds_quarter_turn_about_another_axis.
 5. (the_one_worlds_irrational_turn_word) The one world's word of thirteen ticks of the second way, the pair's
    making at p and one more tick of the second way runs exactly when the pair's mark is open after the thirteen
    ticks, and leaves the composite of Sib's the_one_worlds_irrational_turn.
note: With 2 and 3, the many-tick words of Sib's items 4 to 6 are the one world's words, not one tick at a time:
 point (b) of the matched reading of 07:24 is closed. Each composite in 4 and 5 is stated through any links; read
 under the tube form, it is Sib's statement. Not typed here: the fragment with items (i) to (iv), the limit, a
 miss of the four ticks, or a fresh second way. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFOne.TicksAsWords
open APFPaper1.Continuation

/-- n ticks of the first way leave the second way's axis as it was. -/
theorem endFirst_snd : ∀ (n : ℕ) (c : APFPaper6.TiedGrid.Ctx), (endFirst c n).2 = c.2
  | 0, _ => rfl
  | n + 1, c => endFirst_snd n (c.1 + 1, c.2)

/-- n ticks of the second way leave the first way's axis as it was. -/
theorem endSecond_fst : ∀ (n : ℕ) (c : APFPaper6.TiedGrid.Ctx), (endSecond c n).1 = c.1
  | 0, _ => rfl
  | n + 1, c => endSecond_fst n (c.1, c.2 + 1)

/-- The one world's word of n ticks of the first way runs, and leaves the first way's number run through its own
links along its axes in turn; nothing else changes. -/
theorem the_one_worlds_ticks_of_the_first_way (b : APFOne.MCtx) : ∀ (n : ℕ) (c : APFPaper6.TiedGrid.Ctx)
    (x : APFOne.Quarter.StQ (c, b)) (z : APFOne.Quarter.StQ (endFirst c n, b)),
    Executes APFOne.Quarter.stepQO (ticksFirst b c n) x z ↔
      z = (((x.1.1.1, APFOne.TubeJoint.runFirst x.1.2.1 ((axesFrom c.1 n).map APFOne.Mirror.OneStep.tick)
        x.1.1.2), x.1.2), x.2)
  | 0, c, x, z => by
    show x = z ↔ _
    constructor
    · rintro rfl; rfl
    · intro h; rw [h]; rfl
  | n + 1, c, x, z => by
    show (∃ y, APFOne.Quarter.stepQO _ _ (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick1 c)) x y ∧
      Executes APFOne.Quarter.stepQO (ticksFirst b (c.1 + 1, c.2) n) y z) ↔ _
    constructor
    · rintro ⟨y, ⟨-, rfl⟩, hz⟩
      exact (the_one_worlds_ticks_of_the_first_way b n (c.1 + 1, c.2) _ z).mp hz
    · intro hz
      exact ⟨_, ⟨trivial, rfl⟩, (the_one_worlds_ticks_of_the_first_way b n (c.1 + 1, c.2) _ z).mpr hz⟩

/-- The one world's word of n ticks of the second way runs, and leaves the second way's number run through its own
links along its axes in turn; nothing else changes. -/
theorem the_one_worlds_ticks_of_the_second_way (b : APFOne.MCtx) : ∀ (n : ℕ) (c : APFPaper6.TiedGrid.Ctx)
    (x : APFOne.Quarter.StQ (c, b)) (z : APFOne.Quarter.StQ (endSecond c n, b)),
    Executes APFOne.Quarter.stepQO (ticksSecond b c n) x z ↔
      z = (((x.1.1.1, APFOne.TubeJoint.runSecond x.1.2.2 ((axesFrom c.2 n).map APFOne.Mirror.OneStep.tick)
        x.1.1.2), x.1.2), x.2)
  | 0, c, x, z => by
    show x = z ↔ _
    constructor
    · rintro rfl; rfl
    · intro h; rw [h]; rfl
  | n + 1, c, x, z => by
    show (∃ y, APFOne.Quarter.stepQO _ _ (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 c)) x y ∧
      Executes APFOne.Quarter.stepQO (ticksSecond b (c.1, c.2 + 1) n) y z) ↔ _
    constructor
    · rintro ⟨y, ⟨-, rfl⟩, hz⟩
      exact (the_one_worlds_ticks_of_the_second_way b n (c.1, c.2 + 1) _ z).mp hz
    · intro hz
      exact ⟨_, ⟨trivial, rfl⟩, (the_one_worlds_ticks_of_the_second_way b n (c.1, c.2 + 1) _ z).mpr hz⟩

/-- From axis 0, four ticks run along 1, 2, 0, 1. -/
theorem four_axes : axesFrom 0 4 = [1, 2, 0, 1] := by decide

/-- From axis 0, five ticks run along 1, 2, 0, 1, 2. -/
theorem five_axes : axesFrom 0 5 = [1, 2, 0, 1, 2] := by decide

/-- From axis 1, thirteen ticks run along 2, 0, 1, and so on, ending at 2. -/
theorem thirteen_axes : axesFrom 1 13 = [2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] := by decide

/-- The one world's word of the quarter turn: the pair's making at p, four ticks of the first way and one tick of the
second. It runs exactly when the pair's mark is open at p, and leaves the composite Sib's theorem reads. -/
theorem the_one_worlds_quarter_turn_word (b : APFOne.MCtx) (c : APFPaper6.TiedGrid.Ctx) (p : V3) (u : Bool)
    (x : APFOne.Quarter.StQ (c, b))
    (z : APFOne.Quarter.StQ (((endFirst c 4).1, (endFirst c 4).2 + 1), b)) :
    Executes APFOne.Quarter.stepQO
      (Word.cons (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.mkPair c p u))
        ((ticksFirst b c 4).append (Word.single (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 (endFirst c 4)))))) x z ↔
      APFPaper6.TwoWaysGrid.openPairAt p u x.1.1.2 ∧
      z = (((Function.update x.1.1.1 (APFPaper6.TiedGrid.pairRec c p u) true,
        APFSib.Links.tickSecondThrough (c.2 + 1) (x.1.2.2 (c.2 + 1))
          (APFOne.TubeJoint.runFirst x.1.2.1 ((axesFrom c.1 4).map APFOne.Mirror.OneStep.tick)
            (APFPaper6.TwoWaysGrid.madePairF p u x.1.1.2))), x.1.2), x.2) := by
  rw [executes_cons]
  have e2 : (endFirst c 4).2 = c.2 := endFirst_snd 4 c
  constructor
  · rintro ⟨y, ⟨hr, rfl⟩, hz⟩
    refine ⟨hr, ?_⟩
    obtain ⟨y', h1, h2⟩ := (executes_append _ _ _ _ _).mp hz
    rw [the_one_worlds_ticks_of_the_first_way] at h1
    subst h1
    obtain ⟨y'', ⟨-, rfl⟩, rfl⟩ := h2
    simp only [APFOne.Quarter.actQO, APFOne.Quarter.actQ, APFPaper6.TiedGrid.act, APFPaper6.TiedGrid.madePair, e2]
  · rintro ⟨hr, hz⟩
    refine ⟨_, ⟨hr, rfl⟩, (executes_append _ _ _ _ _).mpr ⟨_, (the_one_worlds_ticks_of_the_first_way b 4 c _ _).mpr rfl,
      _, ⟨trivial, rfl⟩, ?_⟩⟩
    rw [hz]
    simp only [APFOne.Quarter.actQO, APFOne.Quarter.actQ, APFPaper6.TiedGrid.act, APFPaper6.TiedGrid.madePair, e2]
    rfl

/-- The one world's word of the irrational turn: thirteen ticks of the second way, the pair's making at p and one more
tick of the second way. It runs exactly when the pair's mark is open at p after the thirteen ticks, and leaves the
composite Sib's theorem reads. -/
theorem the_one_worlds_irrational_turn_word (b : APFOne.MCtx) (c : APFPaper6.TiedGrid.Ctx) (p : V3) (u : Bool)
    (x : APFOne.Quarter.StQ (c, b))
    (z : APFOne.Quarter.StQ (((endSecond c 13).1, (endSecond c 13).2 + 1), b)) :
    Executes APFOne.Quarter.stepQO
      ((ticksSecond b c 13).append (Word.cons (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.mkPair (endSecond c 13) p u))
        (Word.single (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 (endSecond c 13)))))) x z ↔
      APFPaper6.TwoWaysGrid.openPairAt p u
        (APFOne.TubeJoint.runSecond x.1.2.2 ((axesFrom c.2 13).map APFOne.Mirror.OneStep.tick) x.1.1.2) ∧
      z = (((Function.update x.1.1.1 (APFPaper6.TiedGrid.pairRec (endSecond c 13) p u) true,
        APFSib.Links.tickSecondThrough ((endSecond c 13).2 + 1) (x.1.2.2 ((endSecond c 13).2 + 1))
          (APFPaper6.TwoWaysGrid.madePairF p u
            (APFOne.TubeJoint.runSecond x.1.2.2 ((axesFrom c.2 13).map APFOne.Mirror.OneStep.tick) x.1.1.2))),
        x.1.2), x.2) := by
  rw [executes_append]
  constructor
  · rintro ⟨y, h1, h2⟩
    rw [the_one_worlds_ticks_of_the_second_way] at h1
    subst h1
    obtain ⟨y', ⟨hr, rfl⟩, y'', ⟨-, rfl⟩, rfl⟩ := h2
    exact ⟨hr, rfl⟩
  · rintro ⟨hr, hz⟩
    refine ⟨_, (the_one_worlds_ticks_of_the_second_way b 13 c _ _).mpr rfl, _, ⟨hr, rfl⟩, _, ⟨trivial, rfl⟩, ?_⟩
    rw [hz]
    rfl

end APFOne.TicksAsWords
