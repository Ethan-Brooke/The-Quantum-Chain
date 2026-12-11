/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_Sibs_13_28_route_a_carrying_that_adds_and_takes_a_number_and_its_knock_to_complex_multiples_goes_with_the_knock_or_its_reverse_and_from_one_reading_of_B01
title: Sib's 13:28 route, in tree form. A carrying that adds, takes each number and its knock to complex multiples, and
 has two complex-independent numbers, goes with the knock for every number or with its reverse for every number; the
 multiple comes out common, not assumed. The relay meets the hypotheses. Row 482's carrying for the second axis fails
 them. And from B01, read so that a carrying takes what no continuation tells apart to what no continuation tells apart,
 the complex-multiple hypothesis follows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 07:21 Pacific: "pursue the lead, and check on sibs,
 velocity, and motion items. Make sure those are attached to the spine also." A direction; not a ruling. The author to
 Sib, 07:20, relayed in her MSG 233: "Derive the two open items". Sib's check file Derive1328/CarryingGoesWithTheKnock.lean
 (99cb5624…767f), built at this seat with her results: every audited statement on the three standard axioms. Her
 theorems are carried here with their proofs, in this seat's namespace, on the definitions beside this file.
status: PROVED, of the definitions on file. The hypotheses are hypotheses: adding (20 Nov 13:10, on the 39); a number
 and its knock are the same (on file, by Sib's reading: the knock of both is not seen); the same differ by a complex
 multiple (on file in the one-link world, statement 12, and K2's clause 7a, by Sib's reading); the carrying takes the
 same to the same (the one reading, not typed as B01, the author's); two complex-independent numbers (a condition on the
 carrying, met by the relay). i against minus i is the hand, named and not counted.
statement: in words, as Sib's MSG 233, section 2, numbers them.
 1. Read as two complex numbers, the knock is i times.
 2. Two pairs whose determinant is not nought are complex-independent.
 3. A pair not nought that is a complex multiple of w1 is independent of every w2 that w1 is independent of.
 4. A carrying that adds, takes each number and its knock to complex multiples, and has two complex-independent
    numbers goes with the knock for every number, or with its reverse for every number.
 5. The relay meets the three hypotheses, with multiple i.
 6. Row 482's carrying for the second axis takes a number and its knock to no complex multiple.
 7. From B01, with same read as no continuation tells apart: if a number and its knock are the same, the carrying takes
    the same to the same, and the same differ by a complex multiple, then 4's second hypothesis holds.
 8. 4 and 7 together.
note: Beside the chain, not under it. It does not say that 13:28 is derived: it says 13:28 comes to the readings above
 and the hand. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_SibsCarryingReadAsTwoComplexNumbersAddingAndReversingANumberTheComplexDeterminantOfTwoPairsAndAPairTimesAComplexNumber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links
open Complex (I)

namespace APFOne.SibsCarryingByComplexMultiples

theorem toC_add (a b : Num4) : toC (add4 a b) = toC a + toC b := by
  simp only [toC, add4, Prod.mk_add_mk, Prod.mk.injEq]; push_cast; constructor <;> ring

theorem toC_neg (a : Num4) : toC (neg4 a) = -toC a := by
  simp only [toC, neg4, Prod.neg_mk, Prod.mk.injEq]; push_cast; constructor <;> ring

/-- 1. Read as two complex numbers, the knock is multiplication by i. -/
theorem read_as_two_complex_numbers_the_knock_is_i_times (q : Num4) : toC (iTurn q) = cm I (toC q) := by
  simp only [toC, cm, iTurn, turnInPlace, qmul, Prod.mk.injEq]
  push_cast
  constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem toC_injective : Function.Injective toC := by
  intro a b h
  simp only [toC, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have r := congrArg Complex.re h1
  have x := congrArg Complex.im h1
  have y := congrArg Complex.re h2
  have z := congrArg Complex.im h2
  simp at r x y z
  cases a; cases b; simp_all

theorem cm_add (c : ℂ) (w w' : ℂ × ℂ) : cm c (w + w') = cm c w + cm c w' := by
  simp only [cm, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, mul_add]

theorem cm_cm (c d : ℂ) (w : ℂ × ℂ) : cm c (cm d w) = cm (c * d) w := by
  simp only [cm, mul_assoc]

theorem iTurn_add (a b : Num4) : iTurn (add4 a b) = add4 (iTurn a) (iTurn b) := by
  apply toC_injective
  rw [read_as_two_complex_numbers_the_knock_is_i_times, toC_add, toC_add,
    read_as_two_complex_numbers_the_knock_is_i_times, read_as_two_complex_numbers_the_knock_is_i_times, cm_add]

theorem iTurn_iTurn (a : Num4) : iTurn (iTurn a) = neg4 a := by
  apply toC_injective
  rw [read_as_two_complex_numbers_the_knock_is_i_times, read_as_two_complex_numbers_the_knock_is_i_times,
    toC_neg, cm_cm, Complex.I_mul_I]
  ext <;> simp [cm]

/-- 2. Two pairs with determinant not nought are complex-independent. -/
theorem independent_of_det (w1 w2 : ℂ × ℂ) (h : det2 w1 w2 ≠ 0) (a b : ℂ)
    (h1 : a * w1.1 + b * w2.1 = 0) (h2 : a * w1.2 + b * w2.2 = 0) : a = 0 ∧ b = 0 := by
  unfold det2 at h
  constructor
  · have : a * (w1.1 * w2.2 - w1.2 * w2.1) = 0 := by linear_combination w2.2 * h1 - w2.1 * h2
    exact (mul_eq_zero.1 this).resolve_right h
  · have : b * (w1.1 * w2.2 - w1.2 * w2.1) = 0 := by linear_combination -w1.2 * h1 + w1.1 * h2
    exact (mul_eq_zero.1 this).resolve_right h

/-- 3. A pair not nought that is a complex multiple of `w1` is complex-independent of any `w2` that `w1` is
complex-independent of. -/
theorem det_transfer (w w1 w2 : ℂ × ℂ) (hw : w ≠ 0) (h0 : det2 w w1 = 0) (h12 : det2 w1 w2 ≠ 0) :
    det2 w w2 ≠ 0 := by
  intro h
  apply hw
  unfold det2 at *
  have e1 : (w1.1 * w2.2 - w1.2 * w2.1) * w.1 = 0 := by linear_combination (-w2.1) * h0 + w1.1 * h
  have e2 : (w1.1 * w2.2 - w1.2 * w2.1) * w.2 = 0 := by linear_combination (-w2.2) * h0 + w1.2 * h
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_left h12) ((mul_eq_zero.1 e2).resolve_left h12)

theorem C_zero (C : Num4 → Num4) (hadd : ∀ a b, C (add4 a b) = add4 (C a) (C b)) :
    C ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  have := hadd ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
  simp only [add4, add_zero] at this
  have hr := congrArg Num4.r this; have hx := congrArg Num4.x this
  have hy := congrArg Num4.y this; have hz := congrArg Num4.z this
  simp only at hr hx hy hz
  ext <;> simp <;> omega

theorem C_neg (C : Num4 → Num4) (hadd : ∀ a b, C (add4 a b) = add4 (C a) (C b)) (q : Num4) :
    C (neg4 q) = neg4 (C q) := by
  have := hadd q (neg4 q)
  rw [show add4 q (neg4 q) = ⟨0, 0, 0, 0⟩ by simp [add4, neg4], C_zero C hadd] at this
  have hr := congrArg Num4.r this; have hx := congrArg Num4.x this
  have hy := congrArg Num4.y this; have hz := congrArg Num4.z this
  simp only [add4] at hr hx hy hz
  ext
  · show (C (neg4 q)).r = -(C q).r; omega
  · show (C (neg4 q)).x = -(C q).x; omega
  · show (C (neg4 q)).y = -(C q).y; omega
  · show (C (neg4 q)).z = -(C q).z; omega

/-- 4. **The derivation.** Take a carrying `C` of a way's numbers that adds (20 Nov 13:10). Suppose that for every
number the carrying of the knocked number is a complex multiple of the number's carrying: what no continuation
tells apart is a complex multiple (K2's clause 7a; the one-link file, statement 12). And suppose the carrying's
numbers are not all on one complex line. Then the knocked number's carrying is the carrying knocked, for every
number, or the carrying knocked the other way round, for every number: the carrying goes with the quarter turn,
up to the hand. -/
theorem a_carrying_that_adds_and_takes_a_number_and_its_knock_to_complex_multiples_goes_with_the_knock_or_its_reverse
    (C : Num4 → Num4) (hadd : ∀ a b, C (add4 a b) = add4 (C a) (C b))
    (hobj : ∀ q, ∃ c : ℂ, toC (C (iTurn q)) = cm c (toC (C q)))
    (hspan : ∃ q1 q2, det2 (toC (C q1)) (toC (C q2)) ≠ 0) :
    (∀ q, C (iTurn q) = iTurn (C q)) ∨ (∀ q, C (iTurn q) = iTurn (iTurn (iTurn (C q)))) := by
  choose c hc using hobj
  obtain ⟨q1, q2, h12⟩ := hspan
  have Aadd : ∀ a b, toC (C (iTurn (add4 a b))) = toC (C (iTurn a)) + toC (C (iTurn b)) := fun a b => by
    rw [iTurn_add, hadd, toC_add]
  have Badd : ∀ a b, toC (C (add4 a b)) = toC (C a) + toC (C b) := fun a b => by rw [hadd, toC_add]
  -- the multiple is the same for two complex-independent carryings
  have same : ∀ a b, det2 (toC (C a)) (toC (C b)) ≠ 0 → c a = c (add4 a b) ∧ c b = c (add4 a b) := by
    intro a b h
    have e := Aadd a b
    rw [hc, hc, hc, Badd, cm_add] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [cm, Prod.fst_add, Prod.snd_add] at e1 e2
    obtain ⟨k1, k2⟩ := independent_of_det _ _ h (c a - c (add4 a b)) (c b - c (add4 a b))
      (by linear_combination -e1) (by linear_combination -e2)
    exact ⟨sub_eq_zero.1 k1, sub_eq_zero.1 k2⟩
  have c12 : c q1 = c q2 := by
    obtain ⟨e1, e2⟩ := same q1 q2 h12; rw [e1, e2]
  have hB1 : toC (C q1) ≠ 0 := by
    intro h; apply h12; rw [h]; simp [det2]
  -- every carrying takes the one multiple
  have all : ∀ q, toC (C (iTurn q)) = cm (c q1) (toC (C q)) := by
    intro q
    by_cases hq : toC (C q) = 0
    · rw [hc q, hq]; simp [cm]
    by_cases hd : det2 (toC (C q)) (toC (C q1)) = 0
    · have hd2 := det_transfer _ _ _ hq hd h12
      obtain ⟨e1, e2⟩ := same q q2 hd2
      rw [c12, e2, ← e1]; exact hc q
    · obtain ⟨e1, e2⟩ := same q q1 hd
      rw [e2, ← e1]; exact hc q
  -- the multiple squared is minus one
  have sq : c q1 * c q1 = -1 := by
    have e1 := all (iTurn q1)
    rw [iTurn_iTurn, C_neg C hadd, toC_neg, all q1, cm_cm] at e1
    have f1 := congrArg Prod.fst e1
    have f2 := congrArg Prod.snd e1
    simp only [cm, Prod.fst_neg, Prod.snd_neg] at f1 f2
    by_contra hne
    have hne' : c q1 * c q1 + 1 ≠ 0 := fun h => hne (by linear_combination h)
    apply hB1
    have g1 : (c q1 * c q1 + 1) * (toC (C q1)).1 = 0 := by linear_combination -f1
    have g2 : (c q1 * c q1 + 1) * (toC (C q1)).2 = 0 := by linear_combination -f2
    exact Prod.ext ((mul_eq_zero.1 g1).resolve_left hne') ((mul_eq_zero.1 g2).resolve_left hne')
  have hroot : (c q1 - I) * (c q1 + I) = 0 := by
    linear_combination sq - Complex.I_mul_I
  rcases mul_eq_zero.1 hroot with h | h
  · left
    intro q
    apply toC_injective
    rw [read_as_two_complex_numbers_the_knock_is_i_times, all q, sub_eq_zero.1 h]
  · right
    intro q
    apply toC_injective
    rw [read_as_two_complex_numbers_the_knock_is_i_times, read_as_two_complex_numbers_the_knock_is_i_times,
      read_as_two_complex_numbers_the_knock_is_i_times, cm_cm, cm_cm, all q, eq_neg_of_add_eq_zero_left h]
    congr 1
    linear_combination (-I) * Complex.I_mul_I

/-- 5. The hypotheses are met: the relay, a way's carrying in the derived step, adds, takes a number and its knock
to complex multiples, and its numbers are not on one complex line. -/
theorem the_relay_meets_the_three_hypotheses :
    (∀ a b, APFPaper6.MarkWorld.relay (add4 a b) =
      add4 (APFPaper6.MarkWorld.relay a) (APFPaper6.MarkWorld.relay b)) ∧
    (∀ q, ∃ c : ℂ, toC (APFPaper6.MarkWorld.relay (iTurn q)) = cm c (toC (APFPaper6.MarkWorld.relay q))) ∧
    (∃ q1 q2, det2 (toC (APFPaper6.MarkWorld.relay q1)) (toC (APFPaper6.MarkWorld.relay q2)) ≠ 0) := by
  refine ⟨fun a b => ?_, fun q => ⟨I, ?_⟩, ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩⟩
  · simp only [APFPaper6.MarkWorld.relay, add4]; ext <;> simp <;> ring
  · simp only [toC, cm, iTurn, turnInPlace, qmul, APFPaper6.MarkWorld.relay, Prod.mk.injEq]
    push_cast
    constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp only [toC, det2, APFPaper6.MarkWorld.relay]
    push_cast
    ring_nf
    simp

/-- 6. The other axes are what the complex-multiple hypothesis excludes. Row 482's carrying for the quarter turn
about the second axis, `(1 + k)` times, takes the knocked one to `i + j` and the one to `1 + k`, and `i + j` is no
complex multiple of `1 + k`. -/
theorem the_carrying_row_482_gives_for_the_second_axis_takes_a_number_and_its_knock_to_no_complex_multiple :
    ¬ ∃ c : ℂ, toC (qmul ⟨1, 0, 0, 1⟩ (iTurn ⟨1, 0, 0, 0⟩)) = cm c (toC (qmul ⟨1, 0, 0, 1⟩ ⟨1, 0, 0, 0⟩)) := by
  rintro ⟨c, h⟩
  simp only [toC, cm, iTurn, turnInPlace, qmul, Prod.mk.injEq] at h
  push_cast at h
  obtain ⟨h1, h2⟩ := h
  have hc : c = I := by linear_combination -h1
  rw [hc] at h2
  have := congrArg Complex.re h2
  simp at this
  norm_num at this

/-- 7. **From B01.** Let `Same` be B01's "no continuation tells the two apart". If (i) a number and its knock are
the same, (ii) the carrying takes the same to the same, and (iii) the same differ by a complex multiple, then the
carrying meets statement 4's second hypothesis. (i) is on file (the knock of both is not seen; K2's clause 7a,
part D); (iii) is on file (K2's clause 7a; the one-link file, statement 12); (ii) is what a carrying of B01's
objects is. -/
theorem from_B01_a_carrying_of_objects_takes_a_number_and_its_knock_to_complex_multiples
    (Same : Num4 → Num4 → Prop) (C : Num4 → Num4)
    (hknock : ∀ q, Same (iTurn q) q) (hcarry : ∀ a b, Same a b → Same (C a) (C b))
    (hmult : ∀ a b, Same a b → ∃ c : ℂ, toC a = cm c (toC b)) :
    ∀ q, ∃ c : ℂ, toC (C (iTurn q)) = cm c (toC (C q)) :=
  fun q => hmult _ _ (hcarry _ _ (hknock q))

/-- 8. **Together:** a carrying of B01's objects that adds, with numbers not on one complex line, goes with the
quarter turn or with its reverse. -/
theorem a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    (Same : Num4 → Num4 → Prop) (C : Num4 → Num4)
    (hknock : ∀ q, Same (iTurn q) q) (hcarry : ∀ a b, Same a b → Same (C a) (C b))
    (hmult : ∀ a b, Same a b → ∃ c : ℂ, toC a = cm c (toC b))
    (hadd : ∀ a b, C (add4 a b) = add4 (C a) (C b))
    (hspan : ∃ q1 q2, det2 (toC (C q1)) (toC (C q2)) ≠ 0) :
    (∀ q, C (iTurn q) = iTurn (C q)) ∨ (∀ q, C (iTurn q) = iTurn (iTurn (iTurn (C q)))) :=
  a_carrying_that_adds_and_takes_a_number_and_its_knock_to_complex_multiples_goes_with_the_knock_or_its_reverse
    C hadd (from_B01_a_carrying_of_objects_takes_a_number_and_its_knock_to_complex_multiples Same C hknock hcarry hmult)
    hspan

end APFOne.SibsCarryingByComplexMultiples
