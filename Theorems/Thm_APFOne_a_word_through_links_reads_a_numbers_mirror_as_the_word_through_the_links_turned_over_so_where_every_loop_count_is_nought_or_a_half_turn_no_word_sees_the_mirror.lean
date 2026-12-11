/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_a_word_through_links_reads_a_numbers_mirror_as_the_word_through_the_links_turned_over_so_where_every_loop_count_is_nought_or_a_half_turn_no_word_sees_the_mirror
title: A word of one way through any links reads a number's mirror at the origin as the same word through the links turned over reads the number. So where every loop count is nought or a half turn, no word tells a number from its mirror; and with one link of count n around one square, the mirror is unseen for n nought or two and seen by six ticks and a making for n one or three
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 12:06 Pacific: "Does the fix match physics? If so implement and
 proceed". This seat's scripts outside Lean (12:10 to 12:12 Pacific), which found that one link of count two leaves
 the mirror unseen, that counts one and three see it, and that a quarter turn on every square of one plane leaves it
 unseen. Pass 245 (the mirror); pass 240 (two ways of linking are one turn apart exactly when their loop counts
 agree); Sib's tick through turned links.
status: Every statement is about the SUPPLIED quarter-turn one world, one way, read at the origin. Nothing is
 derived from the inputs. The script's finding that a quarter turn on every square of one plane leaves the mirror
 unseen is not typed here.
statement: in words.
 1. A tick through links, applied to a mirrored field, is the mirror, one quarter turn back, of the tick through the
    links turned over.
 2. So a list of steps through links, run on a mirrored field, is the mirror of the same list run through the links
    turned over.
 3. A word through links reads a number's mirror at the origin as the same word through the links turned over reads
    the number.
 4. A turn at each place with its links, and the common quarter turn, leave every record weight at the origin.
 5. The loop counts of links turned over are the negatives of theirs, and a count is its own negative exactly when
    it is nought or a half turn.
 6. Where every loop count is nought or a half turn, no word through those links tells a number from its mirror at
    the origin.
 7. With one link of count n, the square at the origin has loop count n; for n nought or two no word tells a number
    from its mirror; for n one or three, six ticks and the making with the axis leave the number with both parts one
    and the number with the part against turned over different weights.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here says a weight or a share
 is a probability, and nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint
import Theorems.Thm_APFOne_at_even_links_no_word_tells_a_ways_number_from_its_mirror_at_a_place_and_with_one_link_of_count_one_four_contexts_tell_it_apart_up_to_a_complex_multiple
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_ways_links_are_a_turn_of_even_links_exactly_when_every_loop_count_is_nought_and_at_such_a_state_what_can_follow_is_the_one_worlds

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.Mirror

theorem iPow_lit : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  decide

theorem conjNum_iTurn (q : Num4) : conjNum (iTurn q) = iPow 3 (conjNum q) := by
  show conjNum (iTurn q) = iTurn (iTurn (iTurn (conjNum q)))
  simp only [iTurn_apply, conjNum]
  ext <;> simp

theorem conjNum_iPow (m : ZMod 4) (q : Num4) : conjNum (iPow m q) = iPow (-m) (conjNum q) := by
  rcases iPow_lit m with rfl | rfl | rfl | rfl
  · rfl
  · show conjNum (iTurn q) = iTurn (iTurn (iTurn (conjNum q)))
    simp only [iTurn_apply, conjNum, neg_neg]
  · show conjNum (iTurn (iTurn q)) = iTurn (iTurn (conjNum q))
    simp only [iTurn_apply, conjNum]
  · show conjNum (iTurn (iTurn (iTurn q))) = iTurn (conjNum q)
    simp only [iTurn_apply, conjNum]
    ext <;> simp

theorem mirrorNum_trueFrom (a b : Num4) :
    mirrorNum (trueFrom a b) = trueFrom (conjNum a) (iPow 2 (conjNum b)) := by
  rw [two_quarter_turns_are_the_sign]
  simp only [mirrorNum, trueFrom, conjNum]
  ext <;> simp

theorem tickThrough_eq (k : Fin 3) (lnk : V3 → ZMod 4) (φ : V3 → Num4) (p : V3) :
    tickThrough k lnk φ p = trueFrom (iPow (lnk (behind k p)) (APFPaper6.MarkWorld.relay (φ (behind k p))))
      (iPow (-(lnk p)) (APFPaper6.MarkWorld.relay (φ (ahead k p)))) := rfl

theorem tickThrough_mirror (k : Fin 3) (lnk : V3 → ZMod 4) (n : ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk (mirror n ψ) = mirror (n - 1) (tickThrough k (fun q => -lnk q) ψ) := by
  funext p
  rw [tickThrough_eq]
  simp only [mirror, coord_behind, coord_ahead, relay_iPow, relay_mirrorNum]
  rw [tickThrough_eq, mirrorNum_trueFrom, conjNum_iPow, conjNum_iPow, neg_neg, neg_neg, ← iPow_add, ← iPow_add,
    ← iPow_add, iPow_trueFrom, ← iPow_add, ← iPow_add]
  congr 2 <;> ring


theorem runThrough_mirror (L : APFOne.Quarter.LinksQ) (l : List OneStep) : ∀ (n : ZMod 4) (ψ : V3 → Num4),
    runThrough L l (mirror n ψ) = mirror (n + shiftOf l) (runThrough (negLinks L) l ψ) := by
  induction l with
  | nil => intro n ψ; simp [runThrough, shiftOf]
  | cons st l ih =>
    intro n ψ
    cases st with
    | tick k =>
      simp only [runThrough, shiftOf, tickThrough_mirror, ih]
      congr 1
      ring
    | make q s =>
      simp only [runThrough, shiftOf, make_mirror, ih]
    | knock =>
      simp only [runThrough, shiftOf, knock_mirror, ih]
      congr 1
      ring

theorem a_word_through_links_reads_a_numbers_mirror_as_the_same_word_through_the_links_turned_over_reads_it
    (L : APFOne.Quarter.LinksQ) (l : List OneStep) (s : Bool) (v : Num4) :
    recordWeightThrough L l s (mirrorNum v) = recordWeightThrough (negLinks L) l s v := by
  unfold recordWeightThrough
  rw [onlyAt_origin_mirror, runThrough_mirror]
  simp only [mirror]
  rw [partOn_iPow_mirrorNum, APFOne.Quarter.iPow_keeps_the_weight, weight_mirrorNum]

theorem make_turnAtEach (q : V3) (s : Bool) (g : V3 → ZMod 4) (ψ : V3 → Num4) :
    APFOne.AtAPlace.makeAt q s (turnAtEach g ψ) = turnAtEach g (APFOne.AtAPlace.makeAt q s ψ) := by
  funext p
  by_cases h : p = q
  · subst h
    simp only [APFOne.AtAPlace.makeAt, turnAtEach, onlyAt, if_true, iPow_partOn]
  · simp only [APFOne.AtAPlace.makeAt, turnAtEach, onlyAt, h, if_false, iPow_zero_num]

theorem knock_turnAtEach (g : V3 → ZMod 4) (ψ : V3 → Num4) :
    (fun p => iTurn (turnAtEach g ψ p)) = turnAtEach g (fun p => iTurn (ψ p)) := by
  funext p
  show iPow 1 (iPow (g p) (ψ p)) = iPow (g p) (iPow 1 (ψ p))
  rw [← iPow_add, ← iPow_add, add_comm]

theorem runThrough_turned (g : V3 → ZMod 4) (L : APFOne.Quarter.LinksQ) (l : List OneStep) : ∀ ψ : V3 → Num4,
    runThrough (APFOne.Quarter.turnLinksAll g L) l (turnAtEach g ψ) = turnAtEach g (runThrough L l ψ) := by
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    cases st with
    | tick k =>
      simp only [runThrough]
      rw [show APFOne.Quarter.turnLinksAll g L k = turnLinks k g (L k) from rfl,
        the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place, ih]
    | make q s => simp only [runThrough, make_turnAtEach, ih]
    | knock => simp only [runThrough, knock_turnAtEach, ih]

theorem onlyAt_origin_turned (g : V3 → ZMod 4) (v : Num4) :
    onlyAt ⟨0, 0, 0⟩ (iPow (g ⟨0, 0, 0⟩) v) = turnAtEach g (onlyAt ⟨0, 0, 0⟩ v) := by
  funext p
  by_cases h : p = ⟨0, 0, 0⟩
  · subst h; simp [turnAtEach, onlyAt]
  · simp [turnAtEach, onlyAt, h, iPow_zero_num]

theorem a_turn_at_each_place_with_its_links_leaves_every_record_weight
    (g : V3 → ZMod 4) (L : APFOne.Quarter.LinksQ) (l : List OneStep) (s : Bool) (v : Num4) :
    recordWeightThrough (APFOne.Quarter.turnLinksAll g L) l s (iPow (g ⟨0, 0, 0⟩) v) =
      recordWeightThrough L l s v := by
  unfold recordWeightThrough
  rw [onlyAt_origin_turned, runThrough_turned]
  simp only [turnAtEach]
  rw [← iPow_partOn, APFOne.Quarter.iPow_keeps_the_weight]

theorem the_common_quarter_turn_leaves_every_record_weight (L : APFOne.Quarter.LinksQ) (l : List OneStep) (s : Bool)
    (c : ZMod 4) (v : Num4) : recordWeightThrough L l s (iPow c v) = recordWeightThrough L l s v := by
  have e : APFOne.Quarter.turnLinksAll (fun _ => c) L = L := by
    funext k
    exact turnLinks_const k c (L k)
  have h := a_turn_at_each_place_with_its_links_leaves_every_record_weight (fun _ => c) L l s v
  rw [e] at h
  exact h

theorem loopCount_negLinks (L : APFOne.Quarter.LinksQ) (k k' : Fin 3) (q : V3) :
    APFOne.Quarter.loopCount (negLinks L) k k' q = -APFOne.Quarter.loopCount L k k' q := by
  simp only [APFOne.Quarter.loopCount, negLinks]; ring

theorem nought_or_half : ∀ x : ZMod 4, (x = 0 ∨ x = 2) ↔ -x = x := by
  decide

theorem where_every_loop_count_is_nought_or_a_half_turn_no_word_tells_a_number_from_its_mirror
    (L : APFOne.Quarter.LinksQ)
    (hL : ∀ k k' q, APFOne.Quarter.loopCount L k k' q = 0 ∨ APFOne.Quarter.loopCount L k k' q = 2)
    (l : List OneStep) (s : Bool) (v : Num4) :
    recordWeightThrough L l s (mirrorNum v) = recordWeightThrough L l s v := by
  obtain ⟨g, hg⟩ := (APFOne.Quarter.two_ways_of_linking_are_one_turn_apart_exactly_when_their_loop_counts_agree
    L (negLinks L)).2 (fun k k' q => by rw [loopCount_negLinks]; exact ((nought_or_half _).1 (hL k k' q)).symm)
  rw [a_word_through_links_reads_a_numbers_mirror_as_the_same_word_through_the_links_turned_over_reads_it,
    ← a_turn_at_each_place_with_its_links_leaves_every_record_weight g (negLinks L) l s v, hg,
    the_common_quarter_turn_leaves_every_record_weight]


theorem loopCount_of_one_link (n : ZMod 4) :
    APFOne.Quarter.loopCount (APFOne.Quarter.witnessLinks n) 1 0 ⟨0, 0, 0⟩ = n := by
  simp [APFOne.Quarter.loopCount, APFOne.Quarter.witnessLinks, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_zero_eq]

theorem negLinks_of_one_link (n : ZMod 4) :
    negLinks (APFOne.Quarter.witnessLinks n) = APFOne.Quarter.witnessLinks (-n) := by
  funext k q
  simp only [negLinks, APFOne.Quarter.witnessLinks]
  split_ifs <;> simp

theorem runThrough_sixTickList (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L sixTickList ψ = sixTicksThrough L ψ := rfl

theorem with_one_link_of_count_one_six_ticks_leave_nought_and_thirty_two :
    recordWeightThrough (APFOne.Quarter.witnessLinks 1) sixTickList true ⟨1, 0, 1, 0⟩ = 0 ∧
      recordWeightThrough (APFOne.Quarter.witnessLinks 1) sixTickList true ⟨1, 0, -1, 0⟩ = 32 := by
  unfold recordWeightThrough
  rw [runThrough_sixTickList, runThrough_sixTickList]
  exact with_one_link_of_count_one_six_ticks_and_a_making_tell_them_apart

theorem one_link_of_count_n_around_one_square_sees_the_mirror_exactly_when_n_is_one_or_three (n : ZMod 4) :
    APFOne.Quarter.loopCount (APFOne.Quarter.witnessLinks n) 1 0 ⟨0, 0, 0⟩ = n ∧
      ((n = 0 ∨ n = 2) → ∀ (l : List OneStep) (s : Bool) (v : Num4),
        recordWeightThrough (APFOne.Quarter.witnessLinks n) l s (mirrorNum v) =
          recordWeightThrough (APFOne.Quarter.witnessLinks n) l s v) ∧
      ((n = 1 ∨ n = 3) → recordWeightThrough (APFOne.Quarter.witnessLinks n) sixTickList true ⟨1, 0, 1, 0⟩ ≠
        recordWeightThrough (APFOne.Quarter.witnessLinks n) sixTickList true ⟨1, 0, -1, 0⟩) := by
  refine ⟨loopCount_of_one_link n, fun hn l s v => ?_, fun hn => ?_⟩
  · have e : negLinks (APFOne.Quarter.witnessLinks n) = APFOne.Quarter.witnessLinks n := by
      rw [negLinks_of_one_link, (nought_or_half n).1 hn]
    rw [a_word_through_links_reads_a_numbers_mirror_as_the_same_word_through_the_links_turned_over_reads_it, e]
  · obtain ⟨h0, h32⟩ := with_one_link_of_count_one_six_ticks_leave_nought_and_thirty_two
    rcases hn with rfl | rfl
    · rw [h0, h32]; decide
    · have e : APFOne.Quarter.witnessLinks 3 = negLinks (APFOne.Quarter.witnessLinks 1) := by
        rw [negLinks_of_one_link]; rfl
      rw [e, ← a_word_through_links_reads_a_numbers_mirror_as_the_same_word_through_the_links_turned_over_reads_it,
        ← a_word_through_links_reads_a_numbers_mirror_as_the_same_word_through_the_links_turned_over_reads_it,
        the_two_numbers_are_mirrors, show mirrorNum ⟨1, 0, -1, 0⟩ = ⟨1, 0, 1, 0⟩ by simp [mirrorNum], h0, h32]
      decide

end APFOne.Mirror
