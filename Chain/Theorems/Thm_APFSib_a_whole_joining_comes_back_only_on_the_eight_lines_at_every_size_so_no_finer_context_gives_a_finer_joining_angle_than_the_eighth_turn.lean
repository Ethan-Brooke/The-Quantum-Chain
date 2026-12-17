/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_a_whole_joining_comes_back_only_on_the_eight_lines_at_every_size_so_no_finer_context_gives_a_finer_joining_angle_than_the_eighth_turn
title: A whole joining comes back only on the eight lines, at every size, so no finer context gives a finer joining
 angle than the eighth turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 13:11 Pacific: "Proceed", to "Shall I look at whether a finer context
 gives finer headings, and so a finer joining angle?" (Sib 529 §4, route 2). Used: the builder's row of 9 December,
 `APFOccupant.RawTally.comes_back_exactly_on_the_axes_and_diagonals` (a whole Gaussian number comes back against its
 mirror after some steps exactly when it lies on an axis or a diagonal); the rulings of 20 November 17:50, 18:10
 (a turn in place is a hold when it rearranges the context's own distinctions; a turn that never comes back is not
 a hold at one context) and 21:31 (the turn that joins the two hands is a hold); the tee-up of 20 November, 3C
 (the joining is c times each and s times the other, with whole numbers c and s); the builder's row 360 (pass 364:
 a context of room N holds, on a heading, the whole differences of size at most N).
status: RESEARCH, record 196. Not of record.
statement: in words. A joining with whole numbers c and s is c plus s J, where J done twice is the reverse.
 1. In any ring, if J done twice is the reverse, the joining c plus s J taken n times is a plus b J, where a and b
    are the two parts of the whole two-part number (c, s) taken n times.
 2. For whole numbers c and s: some number of times from once on, (c, s) taken that many times has second part
    nought, exactly when c is nought, s is nought, or c is s or minus s: the eight lines.
 3. So, at every size of c and s, a whole joining whose second part ever vanishes, which is a joining that comes
    back to a plain number, is no joining (s nought), the bare joiner (c nought, a joining angle of a quarter turn,
    the half turn of the headings), or the eighth turn (c is s or minus s, the quarter turn of the headings).
note: What it means. Sib 529 left one way to a light mass from holds at every place: a joining angle smaller than
 the grid's own. A finer context holds larger whole numbers (row 360: room N holds the differences of size at most
 N), so its joinings c plus s J reach finer angles: (2, 1), (3, 1), (3, 2) and so on. By 2 and 3, every one of
 them off the eight lines never comes back, and by the ruling of 18:10 a turn that never comes back is not a hold at
 any context. So at every fineness the joining angle of a hold is the eighth turn or the quarter turn, and on the
 relay walk with holds at every place the mass is the one of Sib 529, a twelfth of a turn a round, or none
 (script `joining_angles_by_room.py` in this packet lists, room by room, the whole joinings a room holds and which
 come back). The same follows with no appeal to the grid: the eight lines are the only whole joinings that come
 back. WHAT IT DOES NOT SHOW. That a joining's numbers must be whole: that is the tee-up's reading, and a joining
 with numbers from a larger ring (with a cube root of one, say) is not covered. Joinings whose c and s are Gaussian
 numbers are not covered either. That the joining turn of the ruling of 21:31 is the map c plus i s G on the relay
 walk's two parts, with G the exchange: that is Sib 529's reading, not typed. Anything about which places hold, or
 about holds at a share. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_a_raw_tally_on_one_ring_with_no_way_beside_its_reverse_and_not_all_one_way_turns_by_infinite_order_exactly_when_its_two_counts_differ_at_three_ways_the_eight_mixes

set_option autoImplicit false

namespace APFSib.JoiningFineness

/-- **1. A joining taken n times.** In any ring where `J` done twice is the reverse, `c + s J` taken `n` times is
`a + b J`, with `(a, b)` the two parts of the whole two-part number `(c, s)` taken `n` times. -/
theorem the_joining_taken_n_times {R : Type*} [Ring R] (J : R) (hJ : J * J = -1) (c s : ℤ) (n : ℕ) :
    ((c : R) + (s : R) * J) ^ n =
      ((((⟨c, s⟩ : GaussianInt) ^ n).re : ℤ) : R) + ((((⟨c, s⟩ : GaussianInt) ^ n).im : ℤ) : R) * J := by
  have hc : ∀ m : ℤ, J * (m : R) = (m : R) * J := fun m => (Int.cast_comm m J).symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    set a := ((⟨c, s⟩ : GaussianInt) ^ n).re
    set b := ((⟨c, s⟩ : GaussianInt) ^ n).im
    have e1 : ((b : R) * J) * ((s : R) * J) = -((b : R) * (s : R)) := by
      rw [mul_assoc, ← mul_assoc J, hc s, mul_assoc, hJ, mul_neg_one, mul_neg]
    have e2 : ((b : R) * J) * (c : R) = (b : R) * (c : R) * J := by rw [mul_assoc, hc c, ← mul_assoc]
    have e3 : (a : R) * ((s : R) * J) = (a : R) * (s : R) * J := by rw [mul_assoc]
    simp only [mul_add, add_mul, e1, e2, e3]
    push_cast
    simp only [neg_mul, one_mul, add_mul]
    abel

/-- **2. The eight lines.** For whole numbers `c` and `s`, some power from the first on of the two-part number
`(c, s)` has second part nought exactly when `c` or `s` is nought or `c` is `s` or `-s`. -/
theorem a_whole_joining_comes_back_only_on_the_eight_lines (c s : ℤ) :
    (∃ n : ℕ, 0 < n ∧ ((⟨c, s⟩ : GaussianInt) ^ n).im = 0) ↔ (c = 0 ∨ s = 0 ∨ c = s ∨ c = -s) := by
  have real : ∀ w : GaussianInt, w.im = 0 ↔ w = star w := by
    intro w
    constructor
    · intro h
      apply Zsqrtd.ext
      · rw [Zsqrtd.re_star]
      · rw [Zsqrtd.im_star, h, neg_zero]
    · intro h
      have := congrArg Zsqrtd.im h
      rw [Zsqrtd.im_star] at this
      omega
  have key : ∀ n : ℕ, ((⟨c, s⟩ : GaussianInt) ^ n).im = 0 ↔
      (⟨c, s⟩ : GaussianInt) ^ n = star (⟨c, s⟩ : GaussianInt) ^ n := by
    intro n
    rw [real, star_pow]
  have h2 := APFOccupant.RawTally.comes_back_exactly_on_the_axes_and_diagonals (⟨c, s⟩ : GaussianInt)
  simp only at h2
  rw [← h2]
  exact exists_congr fun n => and_congr_right fun _ => key n

/-- **3. On the eight lines, four times is a plain number.** -/
theorem on_the_eight_lines_four_times_is_a_plain_number (c s : ℤ) (h : c = 0 ∨ s = 0 ∨ c = s ∨ c = -s) :
    ((⟨c, s⟩ : GaussianInt) ^ 4).im = 0 := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- **4. The first joining off the eight lines never comes back.** The joining `2 + J`, the first a context of room
three holds off the eight lines, never has second part nought, however many times it is taken. -/
theorem two_and_one_never_comes_back (n : ℕ) (hn : 0 < n) : ((⟨2, 1⟩ : GaussianInt) ^ n).im ≠ 0 := by
  intro h
  rcases (a_whole_joining_comes_back_only_on_the_eight_lines 2 1).1 ⟨n, hn, h⟩ with h' | h' | h' | h' <;> omega

end APFSib.JoiningFineness
