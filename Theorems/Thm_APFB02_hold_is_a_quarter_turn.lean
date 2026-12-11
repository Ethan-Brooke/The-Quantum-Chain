/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_hold_is_a_quarter_turn
title: Under B02 as read on holds, a hold that moves every record one opposition away and is never back in two steps is the quarter turn of one pair of the region's distinctions
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS.json revision 2026-11-14.1, declared input B02, second sentence. The two readings
 adopted by the author on 2026-11-14 11:33 HST (RULING_hold_readings_2026-11-14): APFB02.NothingDrawn and
 APFB02.StillHeldAfter. Sentence IV of NOTE_derivation_pass_35_2026-11-13, a named hypothesis. The author,
 2026-11-13 18:21 HST ("Two marks is the minimum").
consumes_inputs: B02's second sentence as a hypothesis (AllSidesHeld), and as read after the hold
 (StillHeldAfter, an adopted reading, not derived).
named_hypotheses: hmove and hnot (sentence IV: something moves). Not an input and not an adopted reading.
statement: (hold_is_quarter_turn_of_one_pair) let every combination of sides of a finite region be held, let
 nothing be drawn by the map h and B02's second sentence still hold after it, let h take every state's record
 one opposition away, and let no record be where it was after two steps. Then there are two different
 distinctions d1, d2 with: d1 after reads d2 before, turned over; d2 after reads d1 before; every other
 distinction reads as before. (quarter_form_two_steps) two steps turn d1 and d2 over and leave the rest.
 (quarter_form_four_steps) four steps bring every record back. (no_move_with_one_distinction) a region with at
 most one distinction has no such hold.
reading: III is now a consequence of B02 as read; given that, IV fixes the hold completely. It acts on one
 pair and on nothing else, it is the quarter turn, and it returns after four steps. "Two marks is the
 minimum" is the last statement.
not_claimed: that a hold moves at all (World S: nothing moves, and the two readings hold); that the size of a
 move is one opposition for a reason the inputs give; anything continuous. In the count model one hold reaches
 three values of the relation between a record and its image: n, n - 2, n - 4.
-/
import Theorems.Thm_APFB02_hold_rearranges_distinctions
import Theorems.Thm_APFPaper5_K1_moves_iff_quarter_turn

set_option autoImplicit false
namespace APFB02

open APFPaper5.K1

theorem hold_is_quarter_turn_of_one_pair {X D : Type*} [Fintype D] [DecidableEq D]
    (reads : D → X → Bool) (h : X → X) (hall : AllSidesHeld reads)
    (hdrawn : NothingDrawn reads h) (hafter : StillHeldAfter reads h)
    (hmove : ∀ x : X,
      overlapOn Finset.univ (fun d => reads d x) (fun d => reads d (h x))
        = ((Finset.univ : Finset D).card : ℝ) - 2)
    (hnot : ∀ x : X, (fun d => reads d (h (h x))) ≠ fun d => reads d x) :
    ∃ d1 d2 : D, d1 ≠ d2 ∧ ∀ x : X,
      reads d1 (h x) = !(reads d2 x) ∧ reads d2 (h x) = reads d1 x ∧
        ∀ d : D, d ≠ d1 → d ≠ d2 → reads d (h x) = reads d x := by
  obtain ⟨sigma, f, hread⟩ := rearranged_of_nothing_drawn reads h hdrawn hafter
  have hrec : ∀ x : X, (fun d => reads d (h x)) = holdStep f sigma (fun d => reads d x) :=
    fun x => funext fun d => hread d x
  have hM : MovesOneAway (holdStep f sigma) := by
    intro v
    obtain ⟨x, hx⟩ := hall v
    have e : (fun d => reads d x) = v := funext hx
    have h1 := hmove x
    rw [hrec x, e] at h1
    exact h1
  have hT : TwoStepsNotBack (holdStep f sigma) := by
    intro v hv
    obtain ⟨x, hx⟩ := hall v
    have e : (fun d => reads d x) = v := funext hx
    apply hnot x
    rw [hrec (h x), hrec x, e, hv]
  obtain ⟨d1, d2, hne, hs, hf⟩ := quarter_turn_of_moves f sigma hM hT
  refine ⟨d1, d2, hne, fun x => ?_⟩
  have hq : (fun d => reads d (h x)) = quarterOn d1 d2 (fun d => reads d x) := by
    rw [hrec x, hs, hf]
    rfl
  obtain ⟨a1, a2, a3⟩ := quarterOn_apply d1 d2 hne (fun d => reads d x)
  exact ⟨(congrFun hq d1).trans a1, (congrFun hq d2).trans a2,
    fun d h1 h2 => (congrFun hq d).trans (a3 d h1 h2)⟩

theorem quarter_form_two_steps {X D : Type*} (reads : D → X → Bool) (h : X → X) (d1 d2 : D)
    (hq : ∀ x : X, reads d1 (h x) = !(reads d2 x) ∧ reads d2 (h x) = reads d1 x ∧
      ∀ d : D, d ≠ d1 → d ≠ d2 → reads d (h x) = reads d x) (x : X) :
    reads d1 (h (h x)) = !(reads d1 x) ∧ reads d2 (h (h x)) = !(reads d2 x) ∧
      ∀ d : D, d ≠ d1 → d ≠ d2 → reads d (h (h x)) = reads d x := by
  obtain ⟨a1, a2, a3⟩ := hq (h x)
  obtain ⟨b1, b2, b3⟩ := hq x
  exact ⟨by rw [a1, b2], by rw [a2, b1], fun d h1 h2 => by rw [a3 d h1 h2, b3 d h1 h2]⟩

theorem quarter_form_four_steps {X D : Type*} (reads : D → X → Bool) (h : X → X) (d1 d2 : D)
    (hq : ∀ x : X, reads d1 (h x) = !(reads d2 x) ∧ reads d2 (h x) = reads d1 x ∧
      ∀ d : D, d ≠ d1 → d ≠ d2 → reads d (h x) = reads d x) (x : X) (d : D) :
    reads d (h (h (h (h x)))) = reads d x := by
  classical
  obtain ⟨a1, a2, a3⟩ := quarter_form_two_steps reads h d1 d2 hq (h (h x))
  obtain ⟨b1, b2, b3⟩ := quarter_form_two_steps reads h d1 d2 hq x
  by_cases h1 : d = d1
  · rw [h1, a1, b1, Bool.not_not]
  · by_cases h2 : d = d2
    · rw [h2, a2, b2, Bool.not_not]
    · rw [a3 d h1 h2, b3 d h1 h2]

theorem no_move_with_one_distinction {X D : Type*} [Fintype D] [DecidableEq D] [Subsingleton D]
    (reads : D → X → Bool) (h : X → X) (hall : AllSidesHeld reads)
    (hdrawn : NothingDrawn reads h) (hafter : StillHeldAfter reads h)
    (hmove : ∀ x : X,
      overlapOn Finset.univ (fun d => reads d x) (fun d => reads d (h x))
        = ((Finset.univ : Finset D).card : ℝ) - 2)
    (hnot : ∀ x : X, (fun d => reads d (h (h x))) ≠ fun d => reads d x) : False := by
  obtain ⟨d1, d2, hne, _⟩ :=
    hold_is_quarter_turn_of_one_pair reads h hall hdrawn hafter hmove hnot
  exact hne (Subsingleton.elim d1 d2)

end APFB02
