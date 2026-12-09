import Derive1328.CarryingGoesWithTheKnock
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links APFSib.CarryingAndTheKnock

namespace APFSib.TheHand

/-- A step of a way through links: a tick along an axis, the occupant's knock at one place, or the common knock. -/
inductive Step
  | tick (k : Fin 3)
  | knockAt (p : V3)
  | knockAll

/-- One step on a field, through links `L`. -/
def step (L : Fin 3 → V3 → ZMod 4) : Step → (V3 → Num4) → (V3 → Num4)
  | .tick k, ψ => tickThrough k (L k) ψ
  | .knockAt p, ψ => fun x => if x = p then iTurn (ψ x) else ψ x
  | .knockAll, ψ => fun x => iTurn (ψ x)

/-- A run of steps, first step first. -/
def run (L : Fin 3 → V3 → ZMod 4) : List Step → (V3 → Num4) → (V3 → Num4)
  | [], ψ => ψ
  | s :: l, ψ => run L l (step L s ψ)

/-- The carrying of a run at a place: the number held alone at `p`, run, read at `p`. -/
def carry (L : Fin 3 → V3 → ZMod 4) (l : List Step) (p : V3) (v : Num4) : Num4 :=
  run L l (APFPaper6.MarkGrid.onlyAt p v) p

theorem turn_one (ψ : V3 → Num4) : turnAtEach (fun _ => (1 : ZMod 4)) ψ = fun x => iTurn (ψ x) := rfl

/-- 1. **Every step of a way, through any links, goes with the common knock.** -/
theorem every_step_goes_with_the_common_knock (L : Fin 3 → V3 → ZMod 4) (s : Step) (ψ : V3 → Num4) :
    step L s (fun x => iTurn (ψ x)) = fun x => iTurn (step L s ψ x) := by
  cases s with
  | tick k =>
    have h := the_common_quarter_turn_needs_no_change_of_links k 1 (L k) ψ
    simpa only [turn_one, step] using h
  | knockAt p =>
    funext x; simp only [step]; split_ifs <;> rfl
  | knockAll => rfl

/-- 2. **So every run does.** -/
theorem every_run_goes_with_the_common_knock (L : Fin 3 → V3 → ZMod 4) (l : List Step) :
    ∀ ψ : V3 → Num4, run L l (fun x => iTurn (ψ x)) = fun x => iTurn (run L l ψ x) := by
  induction l with
  | nil => intro ψ; rfl
  | cons s l ih => intro ψ; simp only [run]; rw [every_step_goes_with_the_common_knock, ih]

/-- 3. **A way's carrying at a place goes with the knock**, through any links: the tube form, nought links, or any. -/
theorem a_ways_carrying_goes_with_the_knock (L : Fin 3 → V3 → ZMod 4) (l : List Step) (p : V3) (v : Num4) :
    carry L l p (iTurn v) = iTurn (carry L l p v) := by
  have e : APFPaper6.MarkGrid.onlyAt p (iTurn v) = fun x => iTurn (APFPaper6.MarkGrid.onlyAt p v x) := by
    funext x; simp only [APFPaper6.MarkGrid.onlyAt]; split_ifs
    · rfl
    · exact iTurn_zero.symm
  simp only [carry, e, every_run_goes_with_the_common_knock]

/-- 4. **The two hands exclude each other.** A carrying that goes with the knock and also with its reverse takes
every number to nought; so one that carries two complex-independent numbers goes with one hand only. -/
theorem going_with_the_knock_and_its_reverse_leaves_nought (C : Num4 → Num4)
    (h1 : ∀ q, C (iTurn q) = iTurn (C q)) (h3 : ∀ q, C (iTurn q) = iTurn (iTurn (iTurn (C q)))) (q : Num4) :
    C q = ⟨0, 0, 0, 0⟩ := by
  have e := (h1 q).symm.trans (h3 q)
  simp only [iTurn_apply, Num4.mk.injEq, neg_neg] at e
  obtain ⟨a, b, c, d⟩ := e
  ext <;> simp only <;> omega

theorem det2_zero_of_nought (C : Num4 → Num4) (hz : ∀ q, C q = ⟨0, 0, 0, 0⟩) (q1 q2 : Num4) :
    det2 (toC (C q1)) (toC (C q2)) = 0 := by
  rw [hz, hz]; simp [det2, toC]

/-- 5. **The hand of a way's carrying is the knock's.** For every run through any links and every place, if the
carrying carries two complex-independent numbers, it goes with the knock and not with its reverse. So of 13:28's
two branches only the first holds for a way's carrying; the hand is not a further choice. -/
theorem the_hand_of_a_ways_carrying_is_the_knocks (L : Fin 3 → V3 → ZMod 4) (l : List Step) (p : V3)
    (hspan : ∃ q1 q2, det2 (toC (carry L l p q1)) (toC (carry L l p q2)) ≠ 0) :
    (∀ q, carry L l p (iTurn q) = iTurn (carry L l p q)) ∧
      ¬ (∀ q, carry L l p (iTurn q) = iTurn (iTurn (iTurn (carry L l p q)))) := by
  refine ⟨a_ways_carrying_goes_with_the_knock L l p, fun h3 => ?_⟩
  obtain ⟨q1, q2, h⟩ := hspan
  exact h (det2_zero_of_nought _ (going_with_the_knock_and_its_reverse_leaves_nought _
    (a_ways_carrying_goes_with_the_knock L l p) h3) q1 q2)

/-- 6. A control: the hypothesis is met. Doing nothing carries the two numbers with one part each apart. -/
theorem doing_nothing_carries_two_independent_numbers (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    det2 (toC (carry L [] p ⟨1, 0, 0, 0⟩)) (toC (carry L [] p ⟨0, 0, 1, 0⟩)) ≠ 0 := by
  simp [carry, run, APFPaper6.MarkGrid.onlyAt, det2, toC]

end APFSib.TheHand
