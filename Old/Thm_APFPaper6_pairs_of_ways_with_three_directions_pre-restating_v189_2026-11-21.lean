/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_pairs_of_ways_with_three_directions
title: With three directions the turn rule does not carry the plain weight at a fixed rate: the pair total of two starts taken the other way round is its mirror, the pair total of a start with itself has only a first part, and the weight from one start is 9, 81 and 985 after one, two and three records
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_PairsOfWays3; Def_APFPaper6_TurnRule3Headings (pass 62); Def_APFPaper6_TurnRule3
 (pass 61). The author's "proceed" of 2026-11-19 08:06 HST.
consumes_inputs: none.
statement: (turn6_step_as_a_sum) one record of the six-heading form of pass 62, written as a sum over the
 six headings with cornerNum: the pair total is said of the same rule. (qconj_qmul, qconj_qconj,
 qmul_assoc, qconj_sum6, sum6_comm) the mirror of a product is the product of the mirrors the other way
 round; the mirror twice is the number; the product does not depend on how it is grouped; the mirror of
 a sum over the headings; a sum over two headings in either order. (mirror_of_the_pair_total3,
 pair_total3_the_other_way_round) the pair total of two starts taken the other way round is its mirror.
 (the_weight3_has_only_a_first_part) so the pair total of a start with itself has nothing in its last
 three parts. (pair_total3_step) one record of the pair total, written out.
 (pair_totals3_of_two_records_one_hop_on_px, and the same for mx, py, my, pz, mz) the thirty-six pair
 totals of two records between places one hop from the start, each reached with its own heading: 81 for
 a place with itself, nothing for two opposite places, and 8 with 8 or minus 8 in one other part for two
 places at a corner. (the_weight3_after_one_two_and_three_records) with every end counted as one, from
 the start with one heading: 9, 81, 985. (two_starts3_at_one_place_have_a_pair_total) the pair total of
 two starts at one place with headings at a corner is (4, 0, 0, -4) after one record.
 (the_weight3_is_not_carried_at_a_fixed_rate) so no whole number multiplies the weight at every record.
reading: nine times nine times nine is 729 and the weight after three records is 985. With three
 directions this seat found, by machine, no signed weight on the headings that the rule carries exactly;
 with two directions there is one (Thm_APFPaper6_pairs_of_ways_and_the_signed_weight).
not_claimed: that no weight of any kind is carried with three directions (the search was over forms that
 are told by the end's heading and its number alone, and is by machine); the spread of the weight, by
 machine only; that the pair total of a start with itself is a sum of squares over the ends (this seat's
 reading; not typed); that two ways meet on the ledger; that this is the ledger's rule; the speed of light.
-/
import Definitions.Def_APFPaper6_PairsOfWays3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem turn6_step_as_a_sum (t : ℕ) (f : V3 → ℤ) (a : V3) (h : Heading) :
    turnTotal6 (t + 1) f a h = sum6 (fun b => qmul (turnTotal6 t f (stepTo3 a b) b) (cornerNum h b)) := by
  have hm : ∀ z : ℤ, z + -1 = z - 1 := fun z => by ring
  cases h <;>
    · simp only [turnTotal6, sum6, cornerNum, stepTo3, headVec, dot, cross, along, add_zero, hm]
      ext <;> simp [plus5, qmul] <;> ring

theorem qconj_qmul (p q : Num4) : qconj (qmul p q) = qmul (qconj q) (qconj p) := by
  ext <;> simp only [qmul, qconj] <;> ring

theorem qconj_qconj (p : Num4) : qconj (qconj p) = p := by
  ext <;> simp only [qconj] <;> ring

theorem qmul_assoc (p q r : Num4) : qmul (qmul p q) r = qmul p (qmul q r) := by
  ext <;> simp only [qmul] <;> ring

theorem qconj_sum6 (F : Heading → Num4) : qconj (sum6 F) = sum6 (fun m => qconj (F m)) := by
  ext <;> simp only [qconj, sum6] <;> ring

theorem sum6_comm (F : Heading → Heading → Num4) :
    sum6 (fun m => sum6 (fun n => F m n)) = sum6 (fun n => sum6 (fun m => F m n)) := by
  ext <;> simp only [sum6] <;> ring

theorem mirror_of_the_pair_total3 (t : ℕ) (f : V3 → Heading → ℤ) (a b : V3) (h g : Heading) :
    qconj (pairTotal3 t f b a g h) = pairTotal3 t f a b h g := by
  induction t generalizing a b h g with
  | zero =>
    by_cases hc : h = g ∧ a = b
    · obtain ⟨rfl, rfl⟩ := hc
      simp [pairTotal3, qconj]
    · have hc' : ¬(g = h ∧ b = a) := fun hx => hc ⟨hx.1.symm, hx.2.symm⟩
      simp [pairTotal3, qconj, hc, hc']
  | succ k ih =>
    simp only [pairTotal3, qconj_sum6, qconj_qmul, qconj_qconj, ih, qmul_assoc]
    exact sum6_comm (fun m n =>
      qmul (qconj (cornerNum h n)) (qmul (pairTotal3 k f (stepTo3 a n) (stepTo3 b m) n m) (cornerNum g m)))

theorem pair_total3_the_other_way_round (t : ℕ) (f : V3 → Heading → ℤ) (a b : V3) (h g : Heading) :
    pairTotal3 t f b a g h = qconj (pairTotal3 t f a b h g) :=
  (mirror_of_the_pair_total3 t f b a g h).symm

theorem the_weight3_has_only_a_first_part (t : ℕ) (f : V3 → Heading → ℤ) (a : V3) (h : Heading) :
    (pairTotal3 t f a a h h).x = 0 ∧ (pairTotal3 t f a a h h).y = 0 ∧ (pairTotal3 t f a a h h).z = 0 := by
  have e := pair_total3_the_other_way_round t f a a h h
  have ex := congrArg Num4.x e
  have ey := congrArg Num4.y e
  have ez := congrArg Num4.z e
  simp only [qconj] at ex ey ez
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- One record of the pair total, written out. -/
theorem pair_total3_step (t : ℕ) (f : V3 → Heading → ℤ) (a b : V3) (h g : Heading) :
    pairTotal3 (t + 1) f a b h g =
      sum6 (fun m => sum6 (fun n =>
        qmul (qmul (qconj (cornerNum h m)) (pairTotal3 t f (stepTo3 a m) (stepTo3 b n) m n))
          (cornerNum g n))) := rfl

/-- The pair totals of two records from the place one hop from the start along `px`, reached with that
heading, and each of the six places one hop from the start, each with the heading it was reached by. -/
theorem pair_totals3_of_two_records_one_hop_on_px :
    pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.px) (stepTo3 ⟨0, 0, 0⟩ Heading.px) Heading.px Heading.px =
        ⟨81, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.px) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) Heading.px Heading.mx =
        ⟨0, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.px) (stepTo3 ⟨0, 0, 0⟩ Heading.py) Heading.px Heading.py =
        ⟨8, 0, 0, -8⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.px) (stepTo3 ⟨0, 0, 0⟩ Heading.my) Heading.px Heading.my =
        ⟨8, 0, 0, 8⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.px) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) Heading.px Heading.pz =
        ⟨8, 0, 8, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.px) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) Heading.px Heading.mz =
        ⟨8, 0, -8, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The pair totals of two records from the place one hop from the start along `mx`, reached with that
heading, and each of the six places one hop from the start, each with the heading it was reached by. -/
theorem pair_totals3_of_two_records_one_hop_on_mx :
    pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) (stepTo3 ⟨0, 0, 0⟩ Heading.px) Heading.mx Heading.px =
        ⟨0, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) Heading.mx Heading.mx =
        ⟨81, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) (stepTo3 ⟨0, 0, 0⟩ Heading.py) Heading.mx Heading.py =
        ⟨8, 0, 0, 8⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) (stepTo3 ⟨0, 0, 0⟩ Heading.my) Heading.mx Heading.my =
        ⟨8, 0, 0, -8⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) Heading.mx Heading.pz =
        ⟨8, 0, -8, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) Heading.mx Heading.mz =
        ⟨8, 0, 8, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The pair totals of two records from the place one hop from the start along `py`, reached with that
heading, and each of the six places one hop from the start, each with the heading it was reached by. -/
theorem pair_totals3_of_two_records_one_hop_on_py :
    pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.py) (stepTo3 ⟨0, 0, 0⟩ Heading.px) Heading.py Heading.px =
        ⟨8, 0, 0, 8⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.py) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) Heading.py Heading.mx =
        ⟨8, 0, 0, -8⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.py) (stepTo3 ⟨0, 0, 0⟩ Heading.py) Heading.py Heading.py =
        ⟨81, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.py) (stepTo3 ⟨0, 0, 0⟩ Heading.my) Heading.py Heading.my =
        ⟨0, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.py) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) Heading.py Heading.pz =
        ⟨8, -8, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.py) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) Heading.py Heading.mz =
        ⟨8, 8, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The pair totals of two records from the place one hop from the start along `my`, reached with that
heading, and each of the six places one hop from the start, each with the heading it was reached by. -/
theorem pair_totals3_of_two_records_one_hop_on_my :
    pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.my) (stepTo3 ⟨0, 0, 0⟩ Heading.px) Heading.my Heading.px =
        ⟨8, 0, 0, -8⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.my) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) Heading.my Heading.mx =
        ⟨8, 0, 0, 8⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.my) (stepTo3 ⟨0, 0, 0⟩ Heading.py) Heading.my Heading.py =
        ⟨0, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.my) (stepTo3 ⟨0, 0, 0⟩ Heading.my) Heading.my Heading.my =
        ⟨81, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.my) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) Heading.my Heading.pz =
        ⟨8, 8, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.my) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) Heading.my Heading.mz =
        ⟨8, -8, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The pair totals of two records from the place one hop from the start along `pz`, reached with that
heading, and each of the six places one hop from the start, each with the heading it was reached by. -/
theorem pair_totals3_of_two_records_one_hop_on_pz :
    pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) (stepTo3 ⟨0, 0, 0⟩ Heading.px) Heading.pz Heading.px =
        ⟨8, 0, -8, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) Heading.pz Heading.mx =
        ⟨8, 0, 8, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) (stepTo3 ⟨0, 0, 0⟩ Heading.py) Heading.pz Heading.py =
        ⟨8, 8, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) (stepTo3 ⟨0, 0, 0⟩ Heading.my) Heading.pz Heading.my =
        ⟨8, -8, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) Heading.pz Heading.pz =
        ⟨81, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) Heading.pz Heading.mz =
        ⟨0, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The pair totals of two records from the place one hop from the start along `mz`, reached with that
heading, and each of the six places one hop from the start, each with the heading it was reached by. -/
theorem pair_totals3_of_two_records_one_hop_on_mz :
    pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) (stepTo3 ⟨0, 0, 0⟩ Heading.px) Heading.mz Heading.px =
        ⟨8, 0, 8, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) (stepTo3 ⟨0, 0, 0⟩ Heading.mx) Heading.mz Heading.mx =
        ⟨8, 0, -8, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) (stepTo3 ⟨0, 0, 0⟩ Heading.py) Heading.mz Heading.py =
        ⟨8, -8, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) (stepTo3 ⟨0, 0, 0⟩ Heading.my) Heading.mz Heading.my =
        ⟨8, 8, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) (stepTo3 ⟨0, 0, 0⟩ Heading.pz) Heading.mz Heading.pz =
        ⟨0, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) (stepTo3 ⟨0, 0, 0⟩ Heading.mz) Heading.mz Heading.mz =
        ⟨81, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem the_weight3_after_one_two_and_three_records :
    pairTotal3 1 (fun _ _ => 1) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ Heading.px Heading.px = ⟨9, 0, 0, 0⟩ ∧
      pairTotal3 2 (fun _ _ => 1) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ Heading.px Heading.px = ⟨81, 0, 0, 0⟩ ∧
      pairTotal3 (2 + 1) (fun _ _ => 1) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ Heading.px Heading.px = ⟨985, 0, 0, 0⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨v_px_px, v_px_mx, v_px_py, v_px_my, v_px_pz, v_px_mz⟩ := pair_totals3_of_two_records_one_hop_on_px
  obtain ⟨v_mx_px, v_mx_mx, v_mx_py, v_mx_my, v_mx_pz, v_mx_mz⟩ := pair_totals3_of_two_records_one_hop_on_mx
  obtain ⟨v_py_px, v_py_mx, v_py_py, v_py_my, v_py_pz, v_py_mz⟩ := pair_totals3_of_two_records_one_hop_on_py
  obtain ⟨v_my_px, v_my_mx, v_my_py, v_my_my, v_my_pz, v_my_mz⟩ := pair_totals3_of_two_records_one_hop_on_my
  obtain ⟨v_pz_px, v_pz_mx, v_pz_py, v_pz_my, v_pz_pz, v_pz_mz⟩ := pair_totals3_of_two_records_one_hop_on_pz
  obtain ⟨v_mz_px, v_mz_mx, v_mz_py, v_mz_my, v_mz_pz, v_mz_mz⟩ := pair_totals3_of_two_records_one_hop_on_mz
  rw [pair_total3_step]
  simp only [sum6, v_px_px, v_px_mx, v_px_py, v_px_my, v_px_pz, v_px_mz, v_mx_px, v_mx_mx, v_mx_py, v_mx_my, v_mx_pz, v_mx_mz, v_py_px, v_py_mx, v_py_py, v_py_my, v_py_pz, v_py_mz, v_my_px, v_my_mx, v_my_py, v_my_my, v_my_pz, v_my_mz, v_pz_px, v_pz_mx, v_pz_py, v_pz_my, v_pz_pz, v_pz_mz, v_mz_px, v_mz_mx, v_mz_py, v_mz_my, v_mz_pz, v_mz_mz]
  decide +kernel

/-- Two different starts at one place: after one record their pair total is not nothing. -/
theorem two_starts3_at_one_place_have_a_pair_total :
    pairTotal3 1 (fun _ _ => 1) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ Heading.px Heading.py = ⟨4, 0, 0, -4⟩ := by
  decide +kernel

theorem the_weight3_is_not_carried_at_a_fixed_rate :
    ¬ ∃ c : ℤ, ∀ t : ℕ,
      (pairTotal3 (t + 1) (fun _ _ => 1) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ Heading.px Heading.px).r =
        c * (pairTotal3 t (fun _ _ => 1) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ Heading.px Heading.px).r := by
  rintro ⟨c, hc⟩
  obtain ⟨w1, w2, w3⟩ := the_weight3_after_one_two_and_three_records
  have h0 := hc 0
  have h2 := hc 2
  rw [w1] at h0
  rw [w3, w2] at h2
  simp [pairTotal3] at h0
  dsimp only at h2
  omega

end APFPaper6.TurnRule3
