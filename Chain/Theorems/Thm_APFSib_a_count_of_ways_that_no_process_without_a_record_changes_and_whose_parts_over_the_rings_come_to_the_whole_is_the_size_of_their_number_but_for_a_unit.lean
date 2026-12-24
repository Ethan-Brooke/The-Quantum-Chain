/-
name: APFSib_a_count_of_ways_that_no_process_without_a_record_changes_and_whose_parts_over_the_rings_come_to_the_whole_is_the_size_of_their_number_but_for_a_unit
title: A count of ways that no process without a record changes, and whose parts over the rings come to the whole, is the size of their number but for a unit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the weak links one by one, Closet 827903b6e, 22 December 2026, on the author's word to him of 19:08, "Back to work - let's strengthen the weak links"; research, carried under
 record 196. Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. the_square_is_forced: a number for every family of ways that keeps the three conditions of `Counts` is a unit times the family's number against itself. the_size_counts: that keeps them.
 2. it_is_the_answers_own_bill: so for an answer's merged runs it is a unit times what they pay when tested against their own ends.
 3. without_the_look, without_the_processes: leave out the second condition, or the first, and other counts pass.
 4. keeps_the_table_iff: a map keeps every family's score against every other exactly when its matrix is a turn.
note: The conditions are hypotheses. The second, that the parts over the rings add to the whole, is in no input, and it shuts out the fourth power. What is counted is ways: that an answer comes
 as often as its count is not said. No probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsAskedOfACountOfWaysAndTheSizeOfAFamily
import Theorems.Thm_APFSib_with_one_wheel_for_each_member_set_in_gear_the_marks_grow_only_as_the_record_does_and_an_answer_of_share_nought_never_comes
import Definitions.Def_APFSib_WheelsInGearAndTheAnswerOfTheWholeThatSaysAString

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

theorem onRing_num (r : Fin n) (F : List (Outs n)) : famNum (onRing r F) 0 = famNum F r := by
  induction F with
  | nil => rfl
  | cons o F ih => show phases _ 0 + famNum (onRing r F) 0 = phases o r + famNum F r; rw [ih]; rfl

theorem sizeOf_rings (F : List (Outs n)) : sizeOf F = ∑ r, Complex.normSq (famNum F r) := by
  rw [sizeOf, dotProduct, Complex.re_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [Pi.star_apply, Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

namespace Counts

variable {Q : ∀ n : ℕ, List (Outs n) → ℝ} (h : Counts Q)

include h

/-- Ways of one size are carried into one another, so they count alike. -/
theorem same_size (F G : List (Outs n)) (e : sizeOf F = sizeOf G) : Q n F = Q n G := by
  have rat : ∀ (F : List (Outs n)) i, famNum F i ∈ ratParts := fun F i => by
    obtain ⟨g, hg⟩ := a_familys_number_is_whole F i
    rw [hg]; exact whole_rat g
  have long : star (famNum F) ⬝ᵥ famNum F = star (famNum G) ⬝ᵥ famNum G := by rw [size_re, size_re (famNum G)]; exact congrArg _ e
  obtain ⟨Un, hU, hab, -, hr⟩ := carried_across (famNum F) (famNum G) 0 long (by simp) (rat F) (rat G)
  obtain ⟨L, hL, S, hS⟩ := branches_that_do (fun _ : Unit => Un) fun _ => hr
  exact h.keeps n L (S ()) F G hL (by rw [hS]; exact hU) (by rw [hS]; exact hab)

theorem same_number (F G : List (Outs n)) (e : famNum F = famNum G) : Q n F = Q n G := h.same_size F G (by rw [sizeOf, sizeOf, e])

end Counts

theorem a_quarter_turn_on : ∃ i : ℂ, Complex.normSq (1 + i) = 2 ∧ ∀ o : Outs 1, phases (cknock o) 0 = i * phases o 0 := by
  refine ⟨Complex.I, by norm_num [Complex.normSq_apply], fun o => ?_⟩
  have e : phases (cknock o) 0 = ph (!o (0, true)) (o (0, false)) := by unfold phases cknock; simp
  have f : phases o 0 = ph (o (0, false)) (o (0, true)) := rfl
  rw [e, f]
  generalize o (0, false) = x
  generalize o (0, true) = y
  cases x <;> cases y <;> simp [ph]

theorem onAll_num (m : ℕ) (P : List (Outs 1)) (r : Fin m) : famNum (P.map (onAll m)) r = famNum P 0 := by
  induction P with
  | nil => rfl
  | cons o P ih => show phases _ r + famNum (P.map (onAll m)) r = phases o 0 + famNum P 0; rw [ih]; rfl

theorem onRing_onAll (m : ℕ) (P : List (Outs 1)) (r : Fin m) : onRing r (P.map (onAll m)) = P := by
  rw [onRing, List.map_map]
  conv_rhs => rw [← List.map_id P]
  refine List.map_congr_left fun o _ => ?_
  funext ⟨x, y⟩; show o (0, y) = o (x, y); rw [Subsingleton.elim x 0]

theorem tilt_num (m : ℕ) : ∃ i : ℂ, Complex.normSq (1 + i) = 2 ∧ ∀ (P : List (Outs 1)) (r : Fin m), famNum (tilt m P) r = if (r : ℕ) = 0 then (1 + i) * famNum P 0 else 0 := by
  obtain ⟨i, hi, t⟩ := a_quarter_turn_on
  refine ⟨i, hi, fun P r => ?_⟩
  induction P with
  | nil => show (0 : ℂ) = _; split_ifs <;> simp [famNum]
  | cons o P ih =>
      have e : famNum (tilt m (o :: P)) r = phases (onAll m o) r + (phases (fun p : Rd m => if (p.1 : ℕ) = 0 then cknock o (0, p.2) else !o (0, p.2)) r + famNum (tilt m P) r) := rfl
      have a : phases (onAll m o) r = phases o 0 := rfl
      rw [e, ih, a]
      by_cases z : (r : ℕ) = 0
      · have b : phases (fun p : Rd m => if (p.1 : ℕ) = 0 then cknock o (0, p.2) else !o (0, p.2)) r = phases (cknock o) 0 := by unfold phases; simp only [z, if_true]
        rw [b, t, if_pos z, if_pos z, famNum_cons, Pi.add_apply]; ring
      · have b : phases (fun p : Rd m => if (p.1 : ℕ) = 0 then cknock o (0, p.2) else !o (0, p.2)) r = -phases o 0 := by
          have := congrFun (the_reverse_reads_minus o) 0
          rw [Pi.neg_apply] at this; rw [← this]; unfold phases; simp only [z, if_false]
        rw [b, if_neg z, if_neg z]; ring

theorem size_onAll (m : ℕ) (P : List (Outs 1)) : sizeOf (P.map (onAll m)) = m * sizeOf P := by
  rw [sizeOf_rings, sizeOf_rings]; simp [onAll_num]

theorem size_tilt (m : ℕ) (hm : 1 ≤ m) (P : List (Outs 1)) : sizeOf (tilt m P) = 2 * sizeOf P := by
  obtain ⟨i, hi, t⟩ := tilt_num m
  rw [sizeOf_rings, sizeOf_rings, Finset.sum_eq_single (⟨0, hm⟩ : Fin m) (fun r _ hr => ?_) (by simp), t, if_pos rfl, Complex.normSq_mul, hi, Fin.sum_univ_one]
  rw [t, if_neg fun z => hr (Fin.ext z)]; simp

namespace Counts

variable {Q : ∀ n : ℕ, List (Outs n) → ℝ} (h : Counts Q)

include h

theorem on_all (m : ℕ) (P : List (Outs 1)) : Q m (P.map (onAll m)) = m * Q 1 P := by
  rw [h.look]; simp [onRing_onAll]

theorem on_tilt (m : ℕ) (hm : 1 ≤ m) (P : List (Outs 1)) : Q m (tilt m P) = Q 1 (tilt 1 P) := by
  obtain ⟨i, -, t⟩ := tilt_num m
  obtain ⟨i', hi', t'⟩ := tilt_num 1
  rw [h.look, Finset.sum_eq_single (⟨0, hm⟩ : Fin m) (fun r _ hr => ?_) (by simp)]
  · refine h.same_size _ _ ?_
    rw [size_tilt 1 le_rfl, ← size_tilt m hm]
    rw [sizeOf_rings, sizeOf_rings, Fin.sum_univ_one, onRing_num,
      Finset.sum_eq_single (⟨0, hm⟩ : Fin m) (fun r _ hr => by rw [t, if_neg fun z => hr (Fin.ext z)]; simp) (by simp)]
  · rw [← h.nothing]
    refine h.same_number _ _ (funext fun x => ?_)
    rw [Subsingleton.elim x 0, onRing_num, t, if_neg fun z => hr (Fin.ext z)]; rfl

/-- One way, on one ring. -/
theorem on_one_ring (P : List (Outs 1)) : Q 1 P = Q 1 [fun _ => false] * sizeOf P := by
  have twice : ∀ P, 2 * Q 1 P = Q 1 (tilt 1 P) := fun P => by
    rw [← h.on_tilt 2 (by norm_num), ← h.same_size (P.map (onAll 2)) _ (by rw [size_onAll, size_tilt 2 (by norm_num)]; norm_num), h.on_all]; norm_num
  obtain ⟨g, hg⟩ := a_familys_number_is_whole P 0
  have m0 := GaussianInt.norm_nonneg g
  have size : sizeOf P = (g.norm.toNat : ℝ) := by
    rw [sizeOf_rings, Fin.sum_univ_one, hg, ← GaussianInt.intCast_real_norm]
    exact_mod_cast (Int.toNat_of_nonneg m0).symm
  have unit : sizeOf ([fun _ => false] : List (Outs 1)) = 1 := by
    rw [sizeOf_rings, Fin.sum_univ_one]; simp [famNum, phases, ph]
  rcases Nat.eq_zero_or_pos g.norm.toNat with z | z
  · rw [size, z, Nat.cast_zero, mul_zero, ← h.nothing]
    refine h.same_size _ _ ?_
    rw [size, z, sizeOf_rings]; simp [famNum]
  · have a := h.on_tilt g.norm.toNat z P
    rw [h.same_size (tilt _ P) ((tilt 1 [fun _ => false]).map (onAll g.norm.toNat)) (by
      rw [size_tilt _ z, size_onAll, size_tilt 1 le_rfl, unit, size]; ring), h.on_all, ← twice, ← twice] at a
    rw [size]; linarith

end Counts

/-- **69. The square is forced.** Whatever is counted, if it keeps the three conditions, it is the size of what the ways come to: their
number against itself. There is no other count but for the unit, which is what a single way on a single ring counts for. -/
theorem the_square_is_forced (Q : ∀ n : ℕ, List (Outs n) → ℝ) (h : Counts Q) (n : ℕ) (F : List (Outs n)) :
    Q n F = Q 1 [fun _ => false] * sizeOf F := by
  rw [h.look, sizeOf_rings, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h.on_one_ring, sizeOf_rings, Fin.sum_univ_one, onRing_num]

/-- The size is such a count. -/
theorem the_size_counts : Counts fun _ F => sizeOf F where
  keeps n L S F G _ hU e := by
    show (_ : ℝ) = _
    rw [sizeOf, sizeOf, ← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  look n F := by
    rw [sizeOf_rings]
    exact Finset.sum_congr rfl fun r _ => by rw [sizeOf_rings, Fin.sum_univ_one, onRing_num]
  nothing := by rw [sizeOf_rings]; simp [famNum]

/-- Without the look it is not forced: the size times itself keeps the other two conditions, and it is not the size but for a unit. -/
theorem without_the_look : ∃ Q : ∀ n : ℕ, List (Outs n) → ℝ,
    (∀ n (L : ℕ) (S : Branch n) (F G : List (Outs n)), 1 ≤ L → (does L S)ᴴ * does L S = 1 → does L S *ᵥ famNum F = famNum G → Q n F = Q n G) ∧
      Q 1 [] = 0 ∧ ¬∃ c : ℝ, ∀ n F, Q n F = c * sizeOf F := by
  refine ⟨fun _ F => sizeOf F ^ 2, fun n L S F G hL hU e => congrArg (· ^ 2) (the_size_counts.keeps n L S F G hL hU e), by simp [the_size_counts.nothing], ?_⟩
  rintro ⟨c, hc⟩
  have a := hc 1 [fun _ => false]
  have b := hc 1 [fun _ => false, fun _ => false]
  have ea : sizeOf ([fun _ => false] : List (Outs 1)) = 1 := by rw [sizeOf_rings, Fin.sum_univ_one]; simp [famNum, phases, ph]
  have eb : sizeOf ([fun _ => false, fun _ => false] : List (Outs 1)) = 4 := by
    rw [sizeOf_rings, Fin.sum_univ_one]; norm_num [famNum, phases, ph, Complex.normSq_apply]
  simp only [ea] at a; simp only [eb] at b; norm_num at a b; linarith

/-- Without the processes that keep no record it is not forced either: each ring's size times itself keeps the other two. -/
theorem without_the_processes : ∃ Q : ∀ n : ℕ, List (Outs n) → ℝ,
    (∀ n (F : List (Outs n)), Q n F = ∑ r, Q 1 (onRing r F)) ∧ Q 1 [] = 0 ∧ ¬∃ c : ℝ, ∀ n F, Q n F = c * sizeOf F := by
  refine ⟨fun _ F => ∑ r, Complex.normSq (famNum F r) ^ 2, fun n F => ?_, by simp [famNum], ?_⟩
  · refine Finset.sum_congr rfl fun r _ => ?_
    show _ = ∑ x, Complex.normSq (famNum (onRing r F) x) ^ 2
    rw [Fin.sum_univ_one, onRing_num]
  rintro ⟨c, hc⟩
  have a := hc 1 [fun _ => false]
  have b := hc 1 [fun _ => false, fun _ => false]
  rw [sizeOf_rings] at a b
  simp only [Fin.sum_univ_one] at a b
  norm_num [famNum, phases, ph, Complex.normSq_apply] at a b
  linarith

/-- **71. Where the first condition gets its force.** A process keeps the table of completed scores, every family against every other,
exactly when its matrix is a turn. So nothing about an answer's own square is asked there. What is kept is K1's table: how each preparation
reads against each test. -/
theorem keeps_the_table_iff (Un : Matrix (Fin n) (Fin n) ℂ) :
    (∀ F G : List (Outs n), (star (Un *ᵥ famNum G) ⬝ᵥ (Un *ᵥ famNum F)).re = (star (famNum G) ⬝ᵥ famNum F).re) ↔ Unᴴ * Un = 1 := by
  constructor
  · intro h
    have k : ∀ F G : List (Outs n), (star (famNum G) ⬝ᵥ ((Unᴴ * Un) *ᵥ famNum F)).re = (star (famNum G) ⬝ᵥ famNum F).re := fun F G => by
      rw [← h F G, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    have pick : ∀ (i : Fin n) (c : GaussianInt), ∃ P : List (Outs n), famNum P = Pi.single i (2 * c.toComplex) := fun i c => by
      obtain ⟨P, hP⟩ := every_doubled_number_is_a_familys (fun r => if r = i then c else 0)
      refine ⟨P, hP.trans (funext fun r => ?_)⟩
      by_cases q : r = i
      · subst q; simp
      · simp [q]
    ext i j
    obtain ⟨F, hF⟩ := pick j 1
    obtain ⟨G, hG⟩ := pick i 1
    obtain ⟨G', hG'⟩ := pick i ⟨0, 1⟩
    have iw : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by rw [GaussianInt.toComplex_def]; simp
    have a := k F G
    have b := k F G'
    rw [hF, hG] at a
    rw [hF, hG', iw] at b
    rw [← Pi.single_star, single_dotProduct, single_dotProduct, mulVec_single] at a b
    simp only [map_one, mul_one, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, star_mul', star_ofNat, Complex.star_def, Complex.conj_I,
      Pi.single_apply] at a b
    rw [one_apply]
    apply Complex.ext
    · split_ifs at a ⊢ with q <;> simp at a ⊢ <;> linarith
    · split_ifs at b ⊢ with q <;> simp at b ⊢ <;> linarith
  · intro h F G
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- **70. So an answer's ways are counted by its own bill.** Its ways are its merged runs from the preparation. What they count for is what
they pay when they are tested against their own ends, each against each, but for the unit. That testing was K5's way of counting the bill. Here
it is not chosen: any count that keeps the three conditions is that one. -/
theorem it_is_the_answers_own_bill (Q : ∀ n : ℕ, List (Outs n) → ℝ) (h : Counts Q) (S : Branch n) (P : List (Outs n)) :
    Q n (endsAfter S P) = Q 1 [fun _ => false] / eps * ownScore eps (T n) S P := by
  rw [the_square_is_forced Q h, ownScore, runScore_eq eps (T n) (hT n), sizeOf, endsAfter_num]
  have e0 := heps.ne'
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp

end APFSib.ClosingOnTheOccupant
