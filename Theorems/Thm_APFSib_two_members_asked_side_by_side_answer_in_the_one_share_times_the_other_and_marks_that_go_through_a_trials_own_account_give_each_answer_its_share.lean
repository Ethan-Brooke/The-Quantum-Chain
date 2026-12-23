/-
name: APFSib_two_members_asked_side_by_side_answer_in_the_one_share_times_the_other_and_marks_that_go_through_a_trials_own_account_give_each_answer_its_share
title: Two members asked side by side answer in the one share times the other, and marks that go through a trial's own account give each answer its share
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the scatter: trials in a row, with every record kept, are one trial, Closet 5110ffd8e, 22 December 2026, on the author's word to him of 18:29, "Good proceed.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. does_both, size_beside, shares_beside: if what a joint asking does is the one's by the other's, the share of the two answers is the one share by the other.
 2. by_its_account: there are marks that go through a trial's own account, and by all of them each answer comes as often as its share.
 3. said_next, every_string: each string of N answers is said by one answer of the whole, and only one.
note: Two members of one context, prepared one beside the other. That trials are run by such marks is a reading, and is not ruled. No probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_MarksThatGoThroughATrialsAccountManyMembersPreparedAlikeAndTheStringThatAnAnswerSays
import Theorems.Thm_APFSib_finitely_many_marks_can_keep_a_trials_account_and_run_so_every_trial_meets_the_five_conditions_and_gives_each_answer_its_share
import Definitions.Def_APFSib_ARuleOnFinitelyManyStatesDrawnAsMarksAndTheMarksOfAnAccount

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k j n m : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

theorem does_both (L L' : ℕ) (S : Branch n) (S' : Branch m) : does (L * L') (branchOfBoth S S') = both (does L S) (does L' S') := by
  rw [does, does, does, branchOfBoth_num, both_smul]; congr 1; push_cast; rw [mul_inv]

theorem size_beside (P : Prep n) (Q : Prep m) (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    star (both A B *ᵥ famNum (besideIt P Q).1) ⬝ᵥ (both A B *ᵥ famNum (besideIt P Q).1) =
      (star (A *ᵥ famNum P.1) ⬝ᵥ (A *ᵥ famNum P.1)) * (star (B *ᵥ famNum Q.1) ⬝ᵥ (B *ᵥ famNum Q.1)) := by
  rw [dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type, dotProduct, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, both_on A B (famNum P.1) (famNum Q.1) (famNum (besideIt P Q).1) (fun i a => pairs_num P.1 Q.1 i a), star_mul', Pi.star_apply, Pi.star_apply]; ring

theorem size_re (v : Fin n → ℂ) : star v ⬝ᵥ v = (((star v ⬝ᵥ v).re : ℝ) : ℂ) :=
  Complex.ext rfl ((Complex.le_def.1 (dotProduct_star_self_nonneg v)).2).symm

include heps hT in
/-- What two trials return side by side, whatever their branches, is the one share by the other. -/
theorem shares_beside (P : Prep n) (Q : Prep m) (M : Full eps (T n) k) (R : Full eps (T m) j) (W : Full eps (T (n * m)) (k * j)) (z : Fin (k * j))
    (h : does W.L (W.S z) = both (does M.L (M.S (finProdFinEquiv.symm z).1)) (does R.L (R.S (finProdFinEquiv.symm z).2))) :
    W.of eps (T (n * m)) (besideIt P Q) z = M.of eps (T n) P (finProdFinEquiv.symm z).1 * R.of eps (T m) Q (finProdFinEquiv.symm z).2 := by
  rw [of_vec eps heps (T (n * m)) (hT _), of_vec eps heps (T n) (hT n), of_vec eps heps (T m) (hT m), h, size_beside]
  have one := size_beside P Q 1 1
  rw [both_ones] at one; simp only [one_mulVec] at one
  rw [one, size_re (_ *ᵥ famNum P.1), size_re (_ *ᵥ famNum Q.1), size_re (famNum P.1), size_re (famNum Q.1), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re, div_mul_div_comm]
  simp only [Complex.ofReal_re]

include heps hT in
/-- There are such marks for every trial, and by all of them each answer comes as often as its share. -/
theorem by_its_account (P : Prep n) (M : Full eps (T n) k) : (∃ μ, ByItsAccount eps T P M μ) ∧ ∀ μ, ByItsAccount eps T P M μ → ∀ o, μ.howOften o = M.of eps (T n) P o := by
  refine ⟨⟨_, _, (out_of_its_own_runs eps heps T hT P M _ (List.Perm.refl _) fun _ => 0).choose, fun _ => 0, List.Perm.refl _, rfl⟩, ?_⟩
  rintro μ ⟨A, hA, d₀, order, rfl⟩ o
  obtain ⟨G, sh⟩ := nets_and_share eps heps T hT P M
  have same := fun o => net_of_any_order order o
  rw [marksOf_howOften _ _ _ (fun o => by rw [same]; exact net_nonneg eps heps T hT P M o) (by simp only [same]; exact G)]
  simp only [same]; exact sh o

theorem said_next (N : ℕ) (x : Fin k) (y : Fin (rings k N)) : said (N + 1) (finProdFinEquiv (x, y)) = x :: said N y := by
  show (finProdFinEquiv.symm _).1 :: said N (finProdFinEquiv.symm _).2 = _; rw [Equiv.symm_apply_apply]

/-- Every string is said by one answer of the whole, and only one. -/
theorem every_string (N : ℕ) : (∀ z : Fin (rings k N), (said N z).length = N) ∧ ∀ w : List (Fin k), w.length = N → ∃! z, said N z = w := by
  induction N with
  | zero =>
      refine ⟨fun _ => rfl, fun w hw => ⟨(⟨0, one_pos⟩ : Fin 1), (List.length_eq_zero_iff.1 hw).symm, fun y _ => ?_⟩⟩
      exact Subsingleton.elim (α := Fin 1) _ _
  | succ N ih =>
      refine ⟨fun z => by rw [said, List.length_cons, ih.1], fun w hw => ?_⟩
      obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
      obtain ⟨z, hz, one⟩ := ih.2 w (by simpa using hw)
      refine ⟨finProdFinEquiv (a, z), by show said (N + 1) _ = _; rw [said_next, hz], fun y hy => ?_⟩
      obtain ⟨⟨a', z'⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := rings k N)).surjective y
      have hy : a' :: said N z' = a :: w := (said_next N a' z').symm.trans hy
      obtain ⟨rfl, hz'⟩ := List.cons.inj hy
      rw [one z' hz']

end APFSib.ClosingOnTheOccupant
