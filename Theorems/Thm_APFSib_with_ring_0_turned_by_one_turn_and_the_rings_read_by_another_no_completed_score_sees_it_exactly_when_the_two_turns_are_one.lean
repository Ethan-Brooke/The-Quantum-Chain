/-
name: APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
title: With ring 0 turned by one turn and the rings read by another, no completed score sees it exactly when the two turns are one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. read_when_both_are_knocked, the_reading_keeps_the_relative_turn: what is read against ring 0 keeps the relative turn alone.
 2. what_no_completed_score_sees_is_the_common_turn: with ring 0 turned by z0 and the rings read by z, every completed score of every kind is what
    copies of doing nothing give, exactly when z is z0.
note: The Auditor (287): the finite statement is of lists of knocks that make the two turns; for any angles it extends to the completed tables by continuity. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

theorem read_when_both_are_knocked (a b : ℕ) (o : Outs (n + 1)) :
    phases (readAgainst (doneTo (holdsOf (knockBoth a b)) o)) = (star (Complex.I ^ a) * Complex.I ^ b) • phases (readAgainst o) := by
  funext r
  rw [read_against, a_run_does_what_its_matrix_does, knockBoth, (both_knocked (n := n) a b).choose_spec, mulVec_diagonal, mulVec_diagonal,
    Pi.smul_apply, read_against, smul_eq_mul, star_mul']
  simp only [Fin.cons_succ, Fin.cons_zero]; ring

/-- **2. The reading keeps the relative turn, and nothing else.** -/
theorem the_reading_keeps_the_relative_turn (A B : List ℕ) (P : List (Outs (n + 1))) :
    famNum ((bothTurned A B P).map readAgainst) = (star (knockNum A) * knockNum B) • famNum (P.map readAgainst) := by
  have one : ∀ a b, famNum ((P.map (doneTo (holdsOf (knockBoth a b)))).map readAgainst) = (star (Complex.I ^ a) * Complex.I ^ b) • famNum (P.map readAgainst) := by
    intro a b
    induction P with
    | nil => simp [famNum]
    | cons p P ih => simp only [List.map_cons, famNum_cons] at ih ⊢; rw [ih, read_when_both_are_knocked, smul_add]
  have two : ∀ a, famNum ((B.flatMap fun b => P.map (doneTo (holdsOf (knockBoth a b)))).map readAgainst) = (star (Complex.I ^ a) * knockNum B) • famNum (P.map readAgainst) := by
    intro a
    induction B with
    | nil => simp [famNum, knockNum]
    | cons b B ih =>
        rw [List.flatMap_cons, List.map_append, famNum_append, one, ih, ← add_smul]; congr 1
        simp only [knockNum, List.map_cons, List.sum_cons]; ring
  unfold bothTurned
  induction A with
  | nil => simp [famNum, knockNum]
  | cons a A ih =>
      rw [List.flatMap_cons, List.map_append, famNum_append, two, ih, ← add_smul]; congr 1
      simp only [knockNum, List.map_cons, List.sum_cons, star_add]; ring

/-- **3. The common phase, at every angle.** Turn ring 0 by `z₀`, against `L₀`, and the rings read by `z`, against `L`. Every
completed score, two-ended or not, of every family of tests and runs on every family of preparations, is what `L₀ L` copies
of doing nothing give, exactly when `z = z₀`. So what no completed record sees is the common turn, whole and alone; and a
test made against ring 0 sees the relative turn, which is the paper's `S¹ × S¹` split into common and relative. -/
theorem what_no_completed_score_sees_is_the_common_turn (hn : 1 ≤ n) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n))
    (hT : ∀ o, Tests (T o) o) (L₀ L : ℕ) (hL₀ : 1 ≤ L₀) (hL : 1 ≤ L) (z₀ z : ℂ) (h₀ : ‖z₀‖ = 1) (h : ‖z‖ = 1) (A B : List ℕ)
    (hA : knockNum A = L₀ * z₀) (hB : knockNum B = L * z) :
    (∀ (P : List (Outs (n + 1))) (E : List (Outs n)) (S : List (List (RMove n))),
      runScore eps T E S ((bothTurned A B P).map readAgainst) = runScore eps T E S (times (L₀ * L) (P.map readAgainst))) ↔ z = z₀ := by
  have num : ∀ P : List (Outs (n + 1)), famNum ((bothTurned A B P).map readAgainst) = ((L₀ * L : ℝ) : ℂ) • (star z₀ * z) • famNum (P.map readAgainst) := by
    intro P
    rw [the_reading_keeps_the_relative_turn, hA, hB, smul_smul]; congr 1
    rw [star_mul', show star (L₀ : ℂ) = L₀ by simp]; push_cast; ring
  have z0 := size_one_inv z₀ h₀
  constructor
  · intro a
    have k := a [fun _ => false] [fun _ => false] [[]]
    rw [runScore_eq eps T hT, runScore_eq eps T hT, num, times_num] at k
    have rd : famNum ([(fun _ => false : Outs (n + 1))].map readAgainst) = fun _ => 1 := by
      funext r
      rw [List.map_cons, List.map_nil, show famNum [readAgainst (fun _ => false : Outs (n + 1))] = phases (readAgainst fun _ => false) by simp [famNum], read_against]
      simp [phases, ph]
    have nd : famNum [(fun _ => false : Outs n)] = fun _ => 1 := by funext r; simp [famNum, phases, ph]
    rw [rd, nd, show runNum [([] : List (RMove n))] = 1 by simp [runNum, ract]] at k
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, dotProduct, Pi.star_apply, star_one, one_mul, Pi.smul_apply, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.real_smul] at k
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have p0 : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
    have p1 : (0 : ℝ) < L := by exact_mod_cast hL
    have re1 : (star z₀ * z).re = 1 := by
      have k2 := mul_left_cancel₀ heps.ne' k
      rw [show (n : ℂ) * (((L₀ * L : ℝ) : ℂ) * (star z₀ * z)) = ((n * (L₀ * L) : ℝ) : ℂ) * (star z₀ * z) by push_cast; ring, Complex.re_ofReal_mul] at k2
      have k3 : ((n : ℂ) * (((L₀ * L : ℕ) : ℝ) : ℂ)).re = n * (L₀ * L) := by push_cast; simp
      rw [k3] at k2
      exact mul_left_cancel₀ (by positivity : (n * (L₀ * L) : ℝ) ≠ 0) (by rw [k2, mul_one])
    have im0 : (star z₀ * z).im = 0 := by
      have : Complex.normSq (star z₀ * z) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_mul, norm_star, h₀, h]; norm_num
      rw [Complex.normSq_apply, re1] at this; nlinarith
    have e : star z₀ * z = 1 := Complex.ext (by rw [re1, Complex.one_re]) (by rw [im0, Complex.one_im])
    calc z = (star z₀ * z₀) * z := by rw [z0, one_mul]
      _ = z₀ * (star z₀ * z) := by ring
      _ = z₀ := by rw [e, mul_one]
  · rintro rfl P E S
    have same : ∀ v : Fin n → ℂ, ((L₀ * L : ℝ) : ℂ) • v = ((L₀ * L : ℕ) : ℝ) • v := fun v => by ext r; simp
    rw [runScore_eq eps T hT, runScore_eq eps T hT, num, times_num, z0, one_smul, same]

end APFSib.K3OnTheOccupant
