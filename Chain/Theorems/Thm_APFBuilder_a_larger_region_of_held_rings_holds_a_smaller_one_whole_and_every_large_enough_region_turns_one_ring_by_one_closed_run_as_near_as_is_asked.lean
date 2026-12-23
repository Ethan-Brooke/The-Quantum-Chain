/-
name: APFBuilder_a_larger_region_of_held_rings_holds_a_smaller_one_whole_and_every_large_enough_region_turns_one_ring_by_one_closed_run_as_near_as_is_asked
title: A larger region of held rings holds a smaller one whole, and every large enough region turns one ring by one closed run as near as is asked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Regions623, 22 December 2026, on the Auditor's message 287 to this seat; research, carried under record 196.
 Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 A region is a context of held rings. The larger one has the smaller one's rings, unchanged, and more beside them.
 1. a_larger_region_holds_a_smaller_one_whole: any experiment of the smaller region, holds and then draws, is one of the larger on its old rings.
    It is allowed there exactly when it was allowed; its bill is the same; the same outputs are drawn; and the new rings are left as they were.
 2. the_smaller_regions_object_is_there: each state of the larger region has one object of the smaller on its old rings, and every one is met.
 3. one_ring_alone_takes_no_more: whatever a loop of common knocks does to all the rings, a loop of as many runs, against the same reference, does to
    one ring and leaves the others. every_turn_of_one_ring_alone_is_had_as_near_as_two_over_N: so 2 N^2 runs do for 2/N there too.
 4. to_any_fineness_in_every_large_enough_region: for every N, every region of 2 N^2 n rings or more, and every turn, a loop of one ring of n comes as
    near as 2/N, and the region does it by one closed run on rings of the members' own, which leaves its other rings alone, keeps no record and
    costs nothing, and which walked back brings the very same object.
 5. a_way_between_two_resolutions_and_a_way_back: with both in one region, one free run walks the first back and does the second; and there is a run back.
note: This is offered on one question of Auditor 287, whether settled families are the author's finer contexts. It reads "to any fineness" as his rulings of
 14 November say it, across larger and larger regions. That the reading is his is not proved here, and K3 is not marked discharged by this row.
 The rebuilt occupant of record 253 only. The size asked of the region is enough; it is not said to be the least. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheOutputsOfASmallerRegionAmongThoseOfALargerAndWhereEachMemberOfAFamilyHasItsRings
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Theorems.Thm_APFBuilder_K3s_loops_are_made_of_full_runs_from_the_seat_on_the_same_rings_each_at_no_more_than_the_whole_bill_and_so_is_the_later_test_that_sees_a_turn
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed

set_option autoImplicit false

namespace APFBuilder.Regions623

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant

variable {n : ℕ}

theorem reads_in_larger {a b : ℕ} (new : Outs b) (p : Outs a) (i : Rd a) : beside new p (inLarger b i) = p i := by
  obtain ⟨r, y⟩ := i
  show beside new p (Fin.natAdd b r, y) = p (r, y)
  simp [beside, -Fin.natAdd_eq_addNat]

theorem marked_in_larger {a b : ℕ} (new : Outs b) (p : Outs a) (D : Finset (Rd a)) :
    D.map (inLarger b) ⊆ marked (beside new p) ↔ D ⊆ marked p := by
  constructor
  · intro h i hi
    have := (Finset.mem_filter.1 (h (Finset.mem_map_of_mem _ hi))).2
    rw [reads_in_larger] at this
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (reads_in_larger _ _ _).trans (Finset.mem_filter.1 (h hj)).2⟩

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

/-- A word of holds and draws, where all that it draws reads marked, runs and ends as said. -/
theorem it_runs (l : List (Hold n)) (x : StM m n) (hx : x.2 = ∅) (D : Finset (Rd n)) (h : D ⊆ marked (doneTo l (readAgainst (m.outs n x.1)))) :
    ∃ y : StM m n, Executes (stepM m) (testWord l D) x y ∧ y.2 = D ∧ readAgainst (m.outs n y.1) = doneTo l (readAgainst (m.outs n x.1)) := by
  obtain ⟨z, h1, h2, h3⟩ := holds_run m l x hx
  obtain ⟨y, hy, ey, b⟩ := drawings_run m D.toList z fun o ho => by
    rw [h2]; exact (Finset.mem_filter.1 (h (Finset.mem_toList.1 ho))).2
  refine ⟨y, h3 _ y hy, ?_, ?_⟩
  · rw [b, h1]; simp
  · rw [ey, h2]

include hC in
/-- **1. A larger region holds a smaller one whole.** Let `X` be a state of a region with `b` rings more, whose old rings read as the
smaller region's state `x` does. Any experiment of the smaller region, holds and then draws, is an experiment of the larger on
its old rings. It is allowed there exactly when it was allowed; it pays the same; and when it is allowed both run, the same
outputs are drawn and no others, the old rings end reading as they did, and the new rings are left as they were. -/
theorem a_larger_region_holds_a_smaller_one_whole {a b : ℕ} (l : List (Hold a)) (D : Finset (Rd a)) (x : StM m a) (X : StM m (b + a))
    (hx : x.2 = ∅) (hX : X.2 = ∅) (new : Outs b) (h : readAgainst (m.outs _ X.1) = beside new (readAgainst (m.outs _ x.1))) :
    (CtM m e C (b + a) X ⟨_, testWord (l.map (right b)) (D.map (inLarger b))⟩ ↔ CtM m e C a x ⟨_, testWord l D⟩) ∧
      calibration e (b + a) (resource (b + a) ⟨_, testWord (l.map (right b)) (D.map (inLarger b))⟩) =
        calibration e a (resource a ⟨_, testWord l D⟩) ∧
      (CtM m e C a x ⟨_, testWord l D⟩ → ∃ (y : StM m a) (Y : StM m (b + a)), Executes (stepM m) (testWord l D) x y ∧
        Executes (stepM m) (testWord (l.map (right b)) (D.map (inLarger b))) X Y ∧ y.2 = D ∧ Y.2 = D.map (inLarger b) ∧
          readAgainst (m.outs _ Y.1) = beside new (readAgainst (m.outs _ y.1))) := by
  have ends : doneTo (l.map (right b)) (readAgainst (m.outs _ X.1)) = beside new (doneTo l (readAgainst (m.outs _ x.1))) := by
    rw [h, right_run]
  have small := APFAuditor.Fixed279.exactMenu m e C hC l x hx D
  have large := APFAuditor.Fixed279.exactMenu m e C hC (l.map (right b)) X hX (D.map (inLarger b))
  rw [ends, marked_in_larger] at large
  refine ⟨large.trans small.symm, ?_, fun go => ?_⟩
  · rw [bill, bill, testWord_draws, testWord_draws, Finset.card_map]
  · have g := small.1 go
    obtain ⟨y, h1, h2, h3⟩ := it_runs m l x hx D g
    obtain ⟨Y, H1, H2, H3⟩ := it_runs m (l.map (right b)) X hX (D.map (inLarger b)) (by rw [ends, marked_in_larger]; exact g)
    exact ⟨y, Y, h1, H1, h2, H2, by rw [H3, ends, h3]⟩

/-- **2. And the object of the smaller region is in the larger.** Every state of the larger region with no record kept has, for its
old rings, one object of the smaller region and one only; and every object of the smaller region is met so. -/
theorem the_smaller_regions_object_is_there {a b : ℕ} :
    (∀ X : StM m (b + a), ∃ x : StM m a, x.2 = ∅ ∧
      readAgainst (m.outs _ x.1) = (fun i => readAgainst (m.outs _ X.1) (inLarger b i)) ∧
        ∀ x' : StM m a, x'.2 = ∅ → readAgainst (m.outs _ x'.1) = (fun i => readAgainst (m.outs _ X.1) (inLarger b i)) →
          APFB01.physicalClass (CtM m e C a) x' = APFB01.physicalClass (CtM m e C a) x) ∧
      ∀ (x : StM m a) (new : Outs b), ∃ X : StM m (b + a), X.2 = ∅ ∧
        readAgainst (m.outs _ X.1) = beside new (readAgainst (m.outs _ x.1)) := by
  constructor
  · intro X
    obtain ⟨z, hz⟩ := m.every a (place fun i => readAgainst (m.outs _ X.1) (inLarger b i))
    refine ⟨(z, ∅), rfl, by rw [hz, every_combination_is_held], fun x' h0 h1 => ?_⟩
    exact what_reads_alike_is_one_object m e C x' (z, ∅) h0 rfl (by rw [h1, hz, every_combination_is_held])
  · intro x new
    obtain ⟨z, hz⟩ := m.every (b + a) (place (beside new (readAgainst (m.outs _ x.1))))
    exact ⟨(z, ∅), rfl, by rw [hz, every_combination_is_held]⟩

/-- A family of runs that knock ring `r` by the first number of each pair, and the others by twice the second. -/
theorem knocks_of_one_and_of_the_others (r : Fin n) : ∀ ps : List (ℕ × ℕ), ∃ S : List (List (RMove n)), S.length = ps.length ∧
    runNum S = diagonal fun s => if s = r then (ps.map fun p => Complex.I ^ p.1).sum else (ps.map fun p => (-1 : ℂ) ^ p.2).sum
  | [] => ⟨[], rfl, by simp [runNum]⟩
  | p :: ps => by
      obtain ⟨S, h1, h2⟩ := knocks_of_one_and_of_the_others r ps
      obtain ⟨w, hw⟩ := turns_after_an_exchange_are_a_run (fun s : Fin n => if s = r then p.1 else 2 * p.2) 1
      refine ⟨w :: S, by simp [h1], ?_⟩
      rw [show runNum (w :: S) = ract w + runNum S from rfl, h2, hw, P_one', Matrix.mul_one, diagonal_add]
      congr 1; funext s
      by_cases hs : s = r
      · simp [hs]
      · simp [hs, pow_mul]

/-- What a family of knocks comes to has whole parts, which together are even or odd as the family's number of members is. -/
theorem knocks_come_to_a_whole_number : ∀ ks : List ℕ, ∃ x y c : ℤ, knockNum ks = (x : ℂ) + y * Complex.I ∧ x + y = ks.length + 2 * c
  | [] => ⟨0, 0, 0, by simp [knockNum], by simp⟩
  | k :: ks => by
      obtain ⟨x, y, c, h1, h2⟩ := knocks_come_to_a_whole_number ks
      have h3 : knockNum (k :: ks) = Complex.I ^ k + knockNum ks := by simp [knockNum]
      have h4 : Complex.I ^ k = Complex.I ^ (k % 4) := by
        conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
      have h5 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rw [h3, h4, h1]
      simp only [List.length_cons]
      push_cast
      generalize k % 4 = j at h5
      interval_cases j
      · exact ⟨x + 1, y, c, by push_cast; ring, by linarith⟩
      · exact ⟨x, y + 1, c, by push_cast; ring, by linarith⟩
      · exact ⟨x - 1, y, c - 1, by push_cast; rw [Complex.I_sq]; ring, by linarith⟩
      · exact ⟨x, y - 1, c - 1, by push_cast; rw [pow_succ, Complex.I_sq]; ring, by linarith⟩

/-- **3. One ring alone takes no more runs than all the rings together.** For every loop of common knocks there is a loop of as many
runs, against the same reference, that turns ring `r` by the same turn and leaves the other rings. -/
theorem one_ring_alone_takes_no_more (r : Fin n) (L : ℕ) (S : List (List (RMove n))) (z : ℂ) (h : LoopNum L S) (hz : turnOf L S = z • 1)
    (hk : ∀ w ∈ S, ∃ k : ℕ, ract w = Complex.I ^ k • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ S' : List (List (RMove n)), S'.length = S.length ∧ LoopNum L S' ∧ turnOf L S' = turnOne r z := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have z1 : ‖z‖ = 1 := a_common_turn_has_size_one hn z ⟨L, S, h, hz⟩
  have L0 : (L : ℂ) ≠ 0 := by have := h.1; exact_mod_cast (show L ≠ 0 by omega)
  have LR : (L : ℝ) ≠ 0 := by exact_mod_cast L0
  -- the numbers of knocks
  have list : ∀ S : List (List (RMove n)), (∀ w ∈ S, ∃ k : ℕ, ract w = Complex.I ^ k • (1 : Matrix (Fin n) (Fin n) ℂ)) →
      ∃ ks : List ℕ, ks.length = S.length ∧ runNum S = knockNum ks • 1 := by
    intro S
    induction S with
    | nil => intro _; exact ⟨[], rfl, by simp [runNum, knockNum]⟩
    | cons w S ih =>
        intro hw
        obtain ⟨k, hk⟩ := hw w List.mem_cons_self
        obtain ⟨ks, a, b⟩ := ih fun w' h' => hw w' (List.mem_cons_of_mem _ h')
        refine ⟨k :: ks, by simp [a], ?_⟩
        rw [show runNum (w :: S) = ract w + runNum S from rfl, hk, b, ← add_smul]; simp [knockNum]
  obtain ⟨ks, len, num⟩ := list S hk
  have kn : knockNum ks = L * z := by
    have := congrArg ((L : ℝ) • ·) hz
    simp only [turnOf, smul_smul, mul_inv_cancel₀ LR, one_smul, num] at this
    have := congrFun (congrFun this r) r
    simpa [Matrix.smul_apply] using this
  -- the reference is no more than the number of runs, and even or odd with it
  have few : L ≤ S.length := (no_family_turns_a_ring_by_less r L S h z (by rw [hz, smul_mulVec, one_mulVec])).1
  obtain ⟨x, y, c, e1, e2⟩ := knocks_come_to_a_whole_number ks
  have size : x ^ 2 + y ^ 2 = (L : ℤ) ^ 2 := by
    have a : Complex.normSq (knockNum ks) = (L : ℝ) ^ 2 := by
      rw [kn, Complex.normSq_mul, Complex.normSq_eq_norm_sq z, z1, Complex.normSq_natCast]; ring
    rw [e1] at a
    have b : Complex.normSq ((x : ℂ) + y * Complex.I) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [b] at a; exact_mod_cast a
  have even : ∃ d : ℕ, S.length = L + 2 * d := by
    have two : (2 : ℤ) ∣ (S.length : ℤ) - L := by
      have p : ∀ t : ℤ, (2 : ℤ) ∣ t ^ 2 - t := fun t => by
        have := Int.even_mul_pred_self t
        rw [show t ^ 2 - t = t * (t - 1) by ring]; exact this.two_dvd
      have q : (S.length : ℤ) - L = ((L : ℤ) ^ 2 - L) - (x ^ 2 - x) - (y ^ 2 - y) - 2 * c := by
        rw [← len]; linarith
      rw [q]
      exact ((((p _).sub (p _)).sub (p _)).sub ⟨c, rfl⟩)
    obtain ⟨d, hd⟩ := two
    exact ⟨d.toNat, by omega⟩
  obtain ⟨d, hd⟩ := even
  obtain ⟨S', l1, l2⟩ := knocks_of_one_and_of_the_others r (ks.zip (List.replicate (L + d) 0 ++ List.replicate d 1))
  have lens : (List.replicate (L + d) 0 ++ List.replicate d 1).length = ks.length := by simp [len, hd]; omega
  have f1 : ((ks.zip (List.replicate (L + d) 0 ++ List.replicate d 1)).map fun p => Complex.I ^ p.1).sum = L * z := by
    rw [← kn, knockNum, show (fun p : ℕ × ℕ => Complex.I ^ p.1) = (fun k : ℕ => Complex.I ^ k) ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip lens.ge]
  have f2 : ((ks.zip (List.replicate (L + d) 0 ++ List.replicate d 1)).map fun p => (-1 : ℂ) ^ p.2).sum = L := by
    rw [show (fun p : ℕ × ℕ => (-1 : ℂ) ^ p.2) = (fun k : ℕ => (-1 : ℂ) ^ k) ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip lens.le]
    simp
  have t : runNum S' = (L : ℂ) • turnOne r z := by
    rw [l2, f1, f2, turnOne]
    ext i j; simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have tt : turnOf L S' = turnOne r z := by
    rw [turnOf, t]; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast
    rw [← mul_assoc, inv_mul_cancel₀ L0, one_mul]
  refine ⟨S', by rw [l1, List.length_zip, lens, min_self, len], ⟨h.1, ?_⟩, tt⟩
  rw [t, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, turnOne_adj, turnOne_mul, size_one_inv z z1, turnOne_one, smul_smul]
  ext i j; simp [Matrix.smul_apply]

/-- **4. One ring alone, as near as wanted, and what it takes.** -/
theorem every_turn_of_one_ring_alone_is_had_as_near_as_two_over_N (r : Fin n) (u : ℂ) (hu : ‖u‖ = 1) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (L : ℕ) (S : List (List (RMove n))) (z : ℂ), LoopNum L S ∧ turnOf L S = turnOne r z ∧ ‖z - u‖ ≤ 2 / N ∧ S.length ≤ 2 * N ^ 2 := by
  obtain ⟨L, S, z, h1, h2, h3, h4, _, h6⟩ := every_turn_is_had_as_near_as_two_over_N (n := n) u hu N hN
  obtain ⟨S', a, b, c⟩ := one_ring_alone_takes_no_more r L S z h1 h2 h6
  exact ⟨L, S', z, b, c, h3, by rw [a]; exact h4⟩

theorem two_parts {a b : ℕ} (q : Outs (a + b)) : q = beside (fun x : Rd a => q (Fin.castAdd b x.1, x.2)) (fun x : Rd b => q (Fin.natAdd a x.1, x.2)) := by
  funext x; obtain ⟨r, y⟩ := x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [beside, -Fin.natAdd_eq_addNat]

theorem old_part {a b : ℕ} (p : Outs a) (q : Outs b) : (fun x : Rd b => beside p q (Fin.natAdd a x.1, x.2)) = q := by
  funext x; simp [beside, -Fin.natAdd_eq_addNat]

theorem new_part {a b : ℕ} (p : Outs a) (q : Outs b) (i : Fin a) (y : Bool) : beside p q (Fin.castAdd b i, y) = p (i, y) := by
  simp [beside]

/-- The members of a larger reading are what is read on each one's rings. -/
theorem members_by_their_rings : ∀ (k : ℕ) (q : Outs (rings n k)),
    members k q = List.ofFn fun i : Fin k => fun x : Rd n => q (ringsOf n k i x.1, x.2)
  | 0, _ => by simp [members]
  | k + 1, q => by
      rw [members, List.ofFn_succ, members_by_their_rings k]
      rfl

theorem each_member_has_rings_of_its_own : ∀ k : ℕ, Function.Injective fun a : Fin k × Fin n => ringsOf n k a.1 a.2
  | 0 => fun a => a.1.elim0
  | k + 1 => by
      rintro ⟨i, r⟩ ⟨j, s⟩ h
      have ih := each_member_has_rings_of_its_own k
      induction i using Fin.cases with
      | zero =>
          induction j using Fin.cases with
          | zero =>
              have w : r = s := Fin.castAdd_injective n (rings n k) h
              rw [w]
          | succ j =>
              exfalso
              have v := congrArg Fin.val h
              have : (r : ℕ) = n + (ringsOf n k j s : ℕ) := v
              have := r.isLt; omega
      | succ i =>
          induction j using Fin.cases with
          | zero =>
              exfalso
              have v := congrArg Fin.val h
              have : n + (ringsOf n k i r : ℕ) = (s : ℕ) := v
              have := s.isLt; omega
          | succ j =>
              have w := ih (a₁ := (i, r)) (a₂ := (j, s)) (Fin.natAdd_injective (rings n k) n h)
              simp only [Prod.mk.injEq] at w
              rw [w.1, w.2]

theorem the_members_take_all_the_rings (k : ℕ) (g : Fin (rings n k)) : ∃ a : Fin k × Fin n, ringsOf n k a.1 a.2 = g := by
  have c : Fintype.card (Fin k × Fin n) = Fintype.card (Fin (rings n k)) := by simp [rings_eq]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨each_member_has_rings_of_its_own k, c⟩).2 g

/-- A run of a region: it is allowed from every state with no record kept, keeps none, and costs nothing. -/
theorem a_run_is_free {G : ℕ} (W : List (RMove G)) (x : StM m G) (hx : x.2 = ∅) :
    (∃ y : StM m G, y.2 = ∅ ∧ Executes (stepM m) (after (holdsOf W) (Word.nil G)) x y ∧
        readAgainst (m.outs _ y.1) = doneTo (holdsOf W) (readAgainst (m.outs _ x.1))) ∧
      CtM m e C G x ⟨G, after (holdsOf W) (Word.nil G)⟩ ∧ calibration e G (resource G ⟨G, after (holdsOf W) (Word.nil G)⟩) = 0 := by
  obtain ⟨y, h1, h2, h3⟩ := holds_run m (holdsOf W) x hx
  have pay : calibration e G (resource G ⟨G, after (holdsOf W) (Word.nil G)⟩) = 0 := by
    rw [bill, after_draws]; simp [drawn]
  exact ⟨⟨y, h1, h3 _ y rfl, h2⟩, ⟨⟨y, h3 _ y rfl⟩, by rw [pay]; exact bot_le⟩, pay⟩

/-- **5. To any fineness, in every large enough region.** One region of `n` rings is what is read: `r` is one of its rings. For every
`N`, every region of `2 N² n` rings or more, and every turn `u`, there is a loop that turns ring `r` and leaves the other rings, by
a turn no further from `u` than `2 / N`; and the region does it by one closed run. Each member of the loop has `n` rings of its
own there. Prepare `p` on each. The run ends, member by member, in the loop's ends, whose number is the reference times the turn
of what `p` had; and it leaves every other ring of the region as it was. From every state with no record kept the run is
allowed, keeps no record and costs nothing; and walked back, either way about, it brings the very same object. -/
theorem to_any_fineness_in_every_large_enough_region (r : Fin n) (N : ℕ) (hN : 1 ≤ N) (G : ℕ) (hG : 2 * N ^ 2 * n ≤ G) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ (L : ℕ) (S : List (List (RMove n))) (z : ℂ), LoopNum L S ∧ turnOf L S = turnOne r z ∧ ‖z - u‖ ≤ 2 / N ∧
      ∃ place : Fin S.length × Fin n → Fin G, Function.Injective place ∧ ∃ W : List (RMove G),
        (∀ (p : Outs n) (q : Outs G), (∀ i x, q (place (i, x.1), x.2) = p x) →
          let ends := List.ofFn fun i : Fin S.length => fun x : Rd n => doneTo (holdsOf W) q (place (i, x.1), x.2)
          ends = endsAfter S [p] ∧ famNum ends = (L : ℝ) • (turnOne r z *ᵥ phases p)) ∧
        (∀ (q : Outs G) (g : Fin G), (∀ a, place a ≠ g) → ∀ y, doneTo (holdsOf W) q (g, y) = q (g, y)) ∧
        ∀ x : StM m G, x.2 = ∅ →
          ((∃ y : StM m G, y.2 = ∅ ∧ Executes (stepM m) (after (holdsOf W) (Word.nil G)) x y ∧
              readAgainst (m.outs _ y.1) = doneTo (holdsOf W) (readAgainst (m.outs _ x.1))) ∧
            CtM m e C G x ⟨G, after (holdsOf W) (Word.nil G)⟩ ∧ calibration e G (resource G ⟨G, after (holdsOf W) (Word.nil G)⟩) = 0) ∧
          ∀ l ∈ [W ++ rwalkBack W, rwalkBack W ++ W], ∃ y : StM m G, Executes (stepM m) (after (holdsOf l) (Word.nil G)) x y ∧ y.2 = ∅ ∧
            drawn (after (holdsOf l) (Word.nil G)) = ∅ ∧ APFB01.physicalClass (CtM m e C G) y = APFB01.physicalClass (CtM m e C G) x := by
  obtain ⟨L, S, z, h1, h2, h3, h4⟩ := every_turn_of_one_ring_alone_is_had_as_near_as_two_over_N r u hu N hN
  have wide : rings n S.length ≤ G := by
    rw [rings_eq]; exact (Nat.mul_le_mul_right n h4).trans hG
  obtain ⟨b, rfl⟩ : ∃ b, G = b + rings n S.length := ⟨G - rings n S.length, by omega⟩
  obtain ⟨W₀, w1, _, _⟩ := a_loop_is_one_closed_run m e C L S h1
  obtain ⟨W, hW⟩ := holds_are_a_run ((holdsOf W₀).map (right b))
  have does : ∀ q : Outs (b + rings n S.length), doneTo (holdsOf W) q =
      beside (fun x : Rd b => q (Fin.castAdd _ x.1, x.2)) (doneTo (holdsOf W₀) fun x => q (Fin.natAdd b x.1, x.2)) := by
    intro q
    rw [hW]
    conv_lhs => rw [two_parts q]
    rw [right_run]
  refine ⟨L, S, z, h1, h2, h3, fun a => Fin.natAdd b (ringsOf n S.length a.1 a.2),
    fun a a' h => each_member_has_rings_of_its_own S.length (Fin.natAdd_injective _ b h), W, fun p q hq => ?_, fun q g hg y => ?_,
    fun x hx => ⟨a_run_is_free m e C W x hx, a_run_walked_back_is_the_same_object m e C W x hx⟩⟩
  · have old : (fun x : Rd (rings n S.length) => q (Fin.natAdd b x.1, x.2)) = many p S.length := by
      apply members_tell_all
      rw [members_many, members_by_their_rings, ← List.ofFn_const]
      congr 1; funext i x; exact hq i x
    have e1 : (List.ofFn fun i : Fin S.length => fun x : Rd n => doneTo (holdsOf W) q (Fin.natAdd b (ringsOf n S.length i x.1), x.2)) =
        members S.length (doneTo (holdsOf W₀) (many p S.length)) := by
      rw [members_by_their_rings, does q, old]
      congr 1; funext i x
      exact congrFun (old_part _ _) (ringsOf n S.length i x.1, x.2)
    refine ⟨e1.trans (w1 p).1, ?_⟩
    show famNum (List.ofFn _) = _
    rw [e1, (w1 p).2, h2]
  · rw [does q]
    induction g using Fin.addCases with
    | left i => exact new_part _ _ i y
    | right j =>
        obtain ⟨a, ha⟩ := the_members_take_all_the_rings S.length j
        exact absurd (congrArg (Fin.natAdd b) ha) (hg a)

/-- **6. A way between two resolutions, and a way back.** Hold both in one region. When the first run has been done, one run walks it
back and does the second. It is allowed, keeps no record and costs nothing. And there is such a run back, to the very same object. -/
theorem a_way_between_two_resolutions_and_a_way_back {G : ℕ} (W W' : List (RMove G)) (o : Outs G) (x : StM m G) (hx : x.2 = ∅)
    (h : readAgainst (m.outs _ x.1) = doneTo (holdsOf W) o) :
    ∃ y : StM m G, y.2 = ∅ ∧ Executes (stepM m) (after (holdsOf (W' ++ rwalkBack W)) (Word.nil G)) x y ∧
      readAgainst (m.outs _ y.1) = doneTo (holdsOf W') o ∧ CtM m e C G x ⟨G, after (holdsOf (W' ++ rwalkBack W)) (Word.nil G)⟩ ∧
      calibration e G (resource G ⟨G, after (holdsOf (W' ++ rwalkBack W)) (Word.nil G)⟩) = 0 ∧
      ∃ x' : StM m G, x'.2 = ∅ ∧ Executes (stepM m) (after (holdsOf (W ++ rwalkBack W')) (Word.nil G)) y x' ∧
        CtM m e C G y ⟨G, after (holdsOf (W ++ rwalkBack W')) (Word.nil G)⟩ ∧
        calibration e G (resource G ⟨G, after (holdsOf (W ++ rwalkBack W')) (Word.nil G)⟩) = 0 ∧
        APFB01.physicalClass (CtM m e C G) x' = APFB01.physicalClass (CtM m e C G) x := by
  have two : ∀ (A B : List (RMove G)) (o : Outs G), doneTo (holdsOf (A ++ rwalkBack B)) (doneTo (holdsOf B) o) = doneTo (holdsOf A) o := by
    intro A B o
    apply phases_tell_all
    rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, ract_app, ract_back, mulVec_mulVec,
      Matrix.mul_assoc, ract_unitary, Matrix.mul_one]
  obtain ⟨⟨y, y1, y2, y3⟩, y4, y5⟩ := a_run_is_free m e C (W' ++ rwalkBack W) x hx
  rw [h, two] at y3
  obtain ⟨⟨x', x1, x2, x3⟩, x4, x5⟩ := a_run_is_free m e C (W ++ rwalkBack W') y y1
  rw [y3, two] at x3
  exact ⟨y, y1, y2, y3, y4, y5, x', x1, x2, x4, x5, what_reads_alike_is_one_object m e C x' x x1 hx (by rw [x3, h])⟩

end APFBuilder.Regions623
