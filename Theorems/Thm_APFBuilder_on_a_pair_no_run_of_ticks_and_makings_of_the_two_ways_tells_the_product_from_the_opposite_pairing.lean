/-
name: APFBuilder_on_a_pair_no_run_of_ticks_and_makings_of_the_two_ways_tells_the_product_from_the_opposite_pairing
title: On a pair, no run of ticks and makings of the two ways tells the product from the opposite pairing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/600 (MSG builder 600), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Any run of ticks and makings takes the pair to the pair of the two runs, and the opposite pair to the opposite pair of
    the same two runs. The four entries have the same squared sizes, and every making is open on both or on neither.
 2. A link's number on the second comes through turned over; so does its knock. The first's knock does not.
 3. A pair beside the pair with both members knocked once leaves nothing on the product, and twice the pair on the other.
 4. With all four rings at 00, the pair's mark on the side alike and a tick of each way leave nothing where both have
    gone ahead on the product, and something on the other.
note: The opposite pair is, by its definition, an ordinary pair with the second member entered as its partner. So 2 to 4 tell apart what was entered, and no word of the grid refuses either. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_ThePairWithTheSecondEnteredAsItsWalkPartnerAndRunsOfTicksAndMakings

set_option autoImplicit false

namespace Builder.EitherPairing600

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open APFPaper6.MarkGrid (tickField onlyAt)

open APFPaper6.MarkWorld (partOn)

open APFOne.WalkPartner

theorem part_tick (k : Fin 3) (m : ZMod 4) (b : V3 → Num4) :
    tickField k (part m b) = part (m - 1) (tickField k b) :=
  funext fun x => a_tick_keeps_the_partnership k m b (part m b) (fun _ => rfl) x

theorem part_making (q : V3) (s : Bool) (m : ZMod 4) (b : V3 → Num4) :
    onlyAt q (partOn s (part m b q)) = part m (onlyAt q (partOn s (b q))) := by
  funext x
  by_cases h : x = q
  · subst h
    cases s <;> ext <;> simp [onlyAt, partOn, part, partner, kp, cmul, cj]
  · ext <;> simp [onlyAt, part, partner, kp, cmul, cj, h]

/-- **1. The product: any run of moves takes the pair to the pair of the two runs** (row 2232, along a run). -/
theorem the_pair_runs (l : List Move) : ∀ a b : V3 → Num4,
    l.foldl (fun F t => onJoint t F) (pairF a b) =
      pairF (l.foldl (fun c t => onFirst t c) a) (l.foldl (fun c t => onSecond t c) b) := by
  induction l with
  | nil => intro a b; rfl
  | cons t l ih =>
    intro a b
    have h : onJoint t (pairF a b) = pairF (onFirst t a) (onSecond t b) := by
      cases t with
      | tick1 k => exact APFSib.TheTwoWayGridFromOne.the_first_ways_tick_on_a_pair k a b
      | tick2 k => exact APFSib.TheTwoWayGridFromOne.the_second_ways_tick_on_a_pair k a b
      | make1 p s => exact APFSib.TheTwoWayGridFromOne.the_first_ways_making_on_a_pair p s a b
      | make2 q s => exact APFSib.TheTwoWayGridFromOne.the_second_ways_making_on_a_pair q s a b
    simp only [List.foldl_cons]
    rw [h]
    exact ih _ _

theorem second_move_on_the_partner (t : Move) (m : ZMod 4) (b : V3 → Num4) :
    ∃ m', onSecond t (part m b) = part m' (onSecond t b) := by
  cases t with
  | tick1 k => exact ⟨m, rfl⟩
  | tick2 k => exact ⟨m - 1, part_tick k m b⟩
  | make1 p s => exact ⟨m, rfl⟩
  | make2 q s => exact ⟨m, part_making q s m b⟩

/-- **2. The opposite pairing: the same run takes the opposite pair to the opposite pair of the same two runs.** -/
theorem the_opposite_pair_runs (l : List Move) (m : ZMod 4) (a b : V3 → Num4) :
    ∃ m', l.foldl (fun F t => onJoint t F) (opposite m a b) =
      opposite m' (l.foldl (fun c t => onFirst t c) a) (l.foldl (fun c t => onSecond t c) b) := by
  have h : ∀ (l : List Move) (m : ZMod 4) (b : V3 → Num4),
      ∃ m', l.foldl (fun c t => onSecond t c) (part m b) = part m' (l.foldl (fun c t => onSecond t c) b) := by
    intro l
    induction l with
    | nil => intro m b; exact ⟨m, rfl⟩
    | cons t l ih =>
      intro m b
      obtain ⟨m1, e⟩ := second_move_on_the_partner t m b
      simp only [List.foldl_cons]
      rw [e]
      exact ih m1 _
  obtain ⟨m', e⟩ := h l m b
  exact ⟨m', by rw [opposite, the_pair_runs, e]; rfl⟩

/-- **3. The four entries have the same squared size, pair by pair.** -/
theorem the_four_entries_weigh_alike (n : ZMod 4) (s : Bool) (a b : Num4) :
    size s (pairOf a (partner n b)).1 = size s (pairOf a b).1 ∧
      size s (pairOf a (partner n b)).2 = size s (pairOf a b).2 := by
  obtain ⟨h1, h2⟩ := a_partner_weighs_the_same_on_each_heading n b
  cases s <;> simp only [size, pairOf, cmul, Bool.false_eq_true, if_true, if_false] <;> constructor
  · linear_combination (a.r ^ 2 + a.x ^ 2) * h2
  · linear_combination (a.y ^ 2 + a.z ^ 2) * h2
  · linear_combination (a.r ^ 2 + a.x ^ 2) * h1
  · linear_combination (a.y ^ 2 + a.z ^ 2) * h1

theorem nought_iff (b : Num4) : b = ⟨0, 0, 0, 0⟩ ↔ size true b = 0 ∧ size false b = 0 := by
  constructor
  · rintro rfl; simp [size]
  · rintro ⟨h, k⟩
    simp only [size, if_true, Bool.false_eq_true, if_false] at h k
    ext <;> simp only
    · nlinarith [sq_nonneg b.r, sq_nonneg b.x]
    · nlinarith [sq_nonneg b.r, sq_nonneg b.x]
    · nlinarith [sq_nonneg b.y, sq_nonneg b.z]
    · nlinarith [sq_nonneg b.y, sq_nonneg b.z]

theorem side_iff (s : Bool) (b : Num4) : MarkWorld.SideOpen s b ↔ size s b ≠ 0 := by
  cases s <;> simp only [MarkWorld.SideOpen, size, if_true, Bool.false_eq_true, if_false]
  · constructor
    · rintro (h | h) e
      · exact h (by nlinarith [sq_nonneg b.y, sq_nonneg b.z])
      · exact h (by nlinarith [sq_nonneg b.y, sq_nonneg b.z])
    · intro h
      by_contra c
      rw [not_or, not_ne_iff, not_ne_iff] at c
      exact h (by rw [c.1, c.2]; ring)
  · constructor
    · rintro (h | h) e
      · exact h (by nlinarith [sq_nonneg b.r, sq_nonneg b.x])
      · exact h (by nlinarith [sq_nonneg b.r, sq_nonneg b.x])
    · intro h
      by_contra c
      rw [not_or, not_ne_iff, not_ne_iff] at c
      exact h (by rw [c.1, c.2]; ring)

/-- **4. Every making of either way is open on both pairings or on neither.** -/
theorem every_making_is_open_on_both_or_neither (n : ZMod 4) (s : Bool) (a b : Num4) :
    (firstOpen s (pairOf a (partner n b)) ↔ firstOpen s (pairOf a b)) ∧
      (secondOpen s (pairOf a (partner n b)) ↔ secondOpen s (pairOf a b)) := by
  have t := the_four_entries_weigh_alike n true a b
  have f := the_four_entries_weigh_alike n false a b
  have w := the_four_entries_weigh_alike n s a b
  constructor
  · cases s <;> simp only [firstOpen, ne_eq, nought_iff, t.1, t.2, f.1, f.2]
  · simp only [secondOpen, side_iff, w.1, w.2]

/-- **5. So after any run, from a pair and from its opposite, at every two places: the same four sizes and the same
open makings.** -/
theorem no_run_of_the_grid_tells_them_apart_on_a_pair (l : List Move) (m : ZMod 4) (a b : V3 → Num4)
    (p q : V3) (s : Bool) :
    let F := l.foldl (fun F t => onJoint t F) (pairF a b) p q
    let G := l.foldl (fun F t => onJoint t F) (opposite m a b) p q
    size s G.1 = size s F.1 ∧ size s G.2 = size s F.2 ∧
      (firstOpen s G ↔ firstOpen s F) ∧ (secondOpen s G ↔ secondOpen s F) := by
  obtain ⟨m', e⟩ := the_opposite_pair_runs l m a b
  intro F G
  have hF : F = pairOf (l.foldl (fun c t => onFirst t c) a p) (l.foldl (fun c t => onSecond t c) b q) := by
    show l.foldl (fun F t => onJoint t F) (pairF a b) p q = _
    rw [the_pair_runs]; rfl
  have hG : G = pairOf (l.foldl (fun c t => onFirst t c) a p)
      (partner (m' + sOf q) (l.foldl (fun c t => onSecond t c) b q)) := by
    show l.foldl (fun F t => onJoint t F) (opposite m a b) p q = _
    rw [e]; rfl
  rw [hF, hG]
  exact ⟨(the_four_entries_weigh_alike _ s _ _).1, (the_four_entries_weigh_alike _ s _ _).2,
    (every_making_is_open_on_both_or_neither _ s _ _).1, (every_making_is_open_on_both_or_neither _ s _ _).2⟩

/-- **6. A link's number on the second way comes through turned over.** With `c2 = 1`, `c1 = 0` it is the knock. -/
theorem a_links_number_comes_through_turned_over (n : ZMod 4) (c1 c2 : ℤ) (a b : Num4) :
    pairOf a (cmul c1 c2 b) = jcmul c1 c2 (pairOf a b) ∧
      pairOf a (partner n (cmul c1 c2 b)) = jcmul c1 (-c2) (pairOf a (partner n b)) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp [pairOf, partner, kp, cj, cmul, jcmul] <;> ring

/-- **7. The first way's knock is forward on both; the second's is forward on the product and back on the other.** -/
theorem the_knocks (n : ZMod 4) (a b : Num4) :
    pairOf (quarter a) (partner n b) = jquarter (pairOf a (partner n b)) ∧
      pairOf a (quarter b) = jquarter (pairOf a b) ∧
      pairOf a (partner n (quarter b)) = jcmul 0 (-1) (pairOf a (partner n b)) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp [pairOf, partner, kp, cj, cmul, jcmul, quarter, jquarter] <;> ring

/-- **8. A sum of two pairs does tell them apart: a pair beside the pair with both members knocked once.** The product
leaves nothing. The other leaves twice the pair. -/
theorem a_sum_of_two_pairs_tells (n : ZMod 4) (a b : Num4) :
    jadd (pairOf a b) (pairOf (quarter a) (quarter b)) = (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) ∧
      jadd (pairOf a (partner n b)) (pairOf (quarter a) (partner n (quarter b))) =
        jcmul 2 0 (pairOf a (partner n b)) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp [pairOf, partner, kp, cj, cmul, jcmul, jadd, nadd, quarter] <;> ring

/-- **9. The pair's own mark makes a sum of two pairs, and one tick of each way then tells the two apart.** What is
left where both went ahead is the first headings' product less the second headings' product. -/
theorem after_the_pairs_mark (a b : Num4) :
    afterTheMark (pairOf a b) =
      (⟨(a.r * b.r - a.x * b.x) - (a.y * b.y - a.z * b.z), (a.r * b.x + a.x * b.r) - (a.y * b.z + a.z * b.y), 0, 0⟩,
        ⟨0, 0, 0, 0⟩) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    (simp [afterTheMark, tickFirst, tickSecond, tickField, MarkGrid.ahead, MarkGrid.behind, MarkWorld.relay, swapJ,
      onlyAtJ, gainPair, zeroJ, pairOf, cmul]; try ring)

/-- **10. On two members with all four rings settled at 00 (each ring's number 1 + i):** after the mark and the two
ticks nothing is there on the product, so no making can run there; on the opposite pairing a making of the first way
can. -/
theorem at_the_settled_rings :
    afterTheMark (pairOf ⟨1, 1, 1, 1⟩ ⟨1, 1, 1, 1⟩) = zeroJ ∧
      ¬ firstOpen true (afterTheMark (pairOf ⟨1, 1, 1, 1⟩ ⟨1, 1, 1, 1⟩)) ∧
      ∀ n, firstOpen true (afterTheMark (pairOf ⟨1, 1, 1, 1⟩ (partner n ⟨1, 1, 1, 1⟩))) := by
  have h : afterTheMark (pairOf ⟨1, 1, 1, 1⟩ ⟨1, 1, 1, 1⟩) = zeroJ := by
    rw [after_the_pairs_mark]; rfl
  refine ⟨h, ?_, ?_⟩
  · rw [h]; simp [firstOpen, zeroJ]
  · intro n
    rw [after_the_pairs_mark]
    fin_cases n <;> simp [firstOpen, partner, kp, cj, cmul, ph] <;> decide

end Builder.EitherPairing600
