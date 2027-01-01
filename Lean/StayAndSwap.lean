/-
Paper 5, the example that condition 5 is needed. No answer is negative, and every process followed by its reverse is an answer that can be had.
This doesn't give every positive element.
Here the processes are "stay", "swap two places", and mixtures of the two. An element `x + y * swap` is written as the pair `(x, y)`.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace PaperFive.Swap

/-- The product of `x + y * swap` and `x' + y' * swap`, since `swap * swap = 1`. Every element is its own reverse, `swap` being symmetric. -/
def times (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- The normalized trace: `swap` has trace nought. -/
def trace (a : ℝ × ℝ) : ℝ := a.1

/-- The positive elements of the algebra are the squares. -/
def Positive (a : ℝ × ℝ) : Prop := ∃ b, a = times b b

/-- A process is a mixture of staying and swapping, up to a factor. -/
def Process (a : ℝ × ℝ) : Prop := 0 ≤ a.1 ∧ 0 ≤ a.2

/-- The answers that are had: `x + y * swap` with `x ≥ y ≥ 0`. -/
def Answer (a : ℝ × ℝ) : Prop := 0 ≤ a.2 ∧ a.2 ≤ a.1

/-- The processes are closed under products (and under reversal, which does nothing), and so the algebra that they span is closed, too. -/
theorem processes_compose {a b : ℝ × ℝ} (ha : Process a) (hb : Process b) : Process (times a b) := by
  obtain ⟨p, q⟩ := ha; obtain ⟨r, t⟩ := hb
  exact ⟨by simp only [times]; positivity, by simp only [times]; positivity⟩

/-- They span it: every element is the difference of two processes. -/
theorem processes_span (a : ℝ × ℝ) : ∃ b c, Process b ∧ Process c ∧ a = (b.1 - c.1, b.2 - c.2) :=
  ⟨(max a.1 0, max a.2 0), (max (-a.1) 0, max (-a.2) 0), ⟨le_max_right _ _, le_max_right _ _⟩, ⟨le_max_right _ _, le_max_right _ _⟩, by
    ext
    · rcases le_total 0 a.1 with h | h <;> simp [h]
    · rcases le_total 0 a.2 with h | h <;> simp [h]⟩

/-- **Both statements hold,** and the answers are closed under sums and factors as well. -/
theorem both_statements_hold : (∀ h, Answer h → ∀ b, 0 ≤ trace (times (times b h) b)) ∧ (∀ a, Process a → Answer (times a a)) ∧
    (∀ a b, Answer a → Answer b → Answer (a.1 + b.1, a.2 + b.2)) ∧ ∀ (c : ℝ) a, 0 ≤ c → Answer a → Answer (c * a.1, c * a.2) := by
  refine ⟨fun h ⟨p, q⟩ b => ?_, fun a ⟨p, q⟩ => ?_, fun a b ⟨p, q⟩ ⟨r, t⟩ => ⟨by simpa using add_nonneg p r, by simpa using add_le_add q t⟩, fun c a hc ⟨p, q⟩ => ⟨mul_nonneg hc p, mul_le_mul_of_nonneg_left q hc⟩⟩
  · have e : trace (times (times b h) b) = (h.1 - h.2) * (b.1 ^ 2 + b.2 ^ 2) + h.2 * (b.1 + b.2) ^ 2 := by simp only [trace, times]; ring
    rw [e]
    have : 0 ≤ h.1 - h.2 := by linarith
    positivity
  · exact ⟨by simp only [times]; positivity, by simp only [times]; nlinarith [sq_nonneg (a.1 - a.2)]⟩

/-- **And positivity isn't exact:** `2 - 2 * swap` is the square of `1 - swap`, so it is positive, and it is not among the answers. -/
theorem and_yet_one_is_missing : Positive (2, -2) ∧ ¬ Answer (2, -2) := by
  refine ⟨⟨(1, -1), ?_⟩, fun h => by have := h.1; norm_num at this⟩
  norm_num [times]

/-- What would close the gap here: if "not e" is an answer whenever `e` is one that never exceeds certainty. -/
theorem not_e_would_do : Answer (1 / 2, 1 / 2) ∧ ((1 : ℝ) - 1 / 2, (0 : ℝ) - 1 / 2) = (1 / 2, -(1 / 2)) := by
  refine ⟨⟨by norm_num, le_rfl⟩, by norm_num⟩

end PaperFive.Swap
