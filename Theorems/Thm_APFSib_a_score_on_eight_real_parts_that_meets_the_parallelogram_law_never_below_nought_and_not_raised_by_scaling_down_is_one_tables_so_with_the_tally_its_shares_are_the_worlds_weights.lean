/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_score_on_eight_real_parts_that_meets_the_parallelogram_law_never_below_nought_and_not_raised_by_scaling_down_is_one_tables_so_with_the_tally_its_shares_are_the_worlds_weights
title: A score on eight real parts that meets the parallelogram law, is never below nought and is not raised by
 scaling down is one table's; so with the tally its shares are the world's weights
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 20:16 Pacific: "Proceed", on this seat's line before it: "Next I try to type the
 fourth piece". The builder's MSG_376 (19:42): "Piece 1d. I have not begun it, nor lead B. It is yours." The
 builder's row 271 (APFOne.ParallelogramThm: the law gives a symmetric form that adds in each place) and his
 row 274 (APFOne.CrossingThm: no three-way term with a thing and its opposite alike gives the law). This
 seat's rows 272 and 266. Definitions: APFSib.SpanShare, APFSib.JointWays, APFSib.UnitWays, APFSib.ScoreShare,
 the hinge of 2026-11-27. The argument from the law to a table that scales is Jordan and von Neumann's with
 the usual step for a bounded adding map; it is from general knowledge and was not looked up.
status: PROVED, from the files named. It is piece 1d of the L1 table, version 2, under three named conditions on
 a score said of the whole span: the parallelogram law there, never below nought, not raised by scaling down.
 None of the three is derived.
statement: in words.
 1. An adding map of the real line that is bounded between nought and one scales: its value at t is t times
    its value at one.
 2. A score on n real parts that meets the parallelogram law, is never below nought, and is not raised when a
    thing is scaled down by a number between nought and one, is the double sum of a symmetric table.
 3. (the_share_of_a_score_that_is_a_tables_is_that_tables_share) Where a score on the eight real parts is a
    table's double sum, the share it gives is that table's share of row 267, with meetings read and held.
 4. Take a score on the eight real parts with item 2's three conditions. Let it score the number of every
    tally of unit ways on a joint as a table on pairs of unit ways summed over the tally's pairs, where that
    table is nought between corners, is kept by a knock of both ways, is turned over by crossing the second
    way, and is c on the first reading of each corner with itself. Then on all eight real parts the score is
    c / 2 times the sum of their squares.
 5. With c not nought, the share that score gives every effect of the joint on every mixture is the world's
    weight, with meetings read and with meetings held or read.
 6. For the one world, at every s0 whose carriers share a parity, the far end as ruled gives those shares by
    the trace rule.
 7. Item 6 with no three-way term on the span, and a thing and its opposite scoring alike, in place of the
    law.
note: What it shows. In rows 267 to 273 the share was a table's, and off the whole numbers the table was given.
 Here no table is given. The score is said of what the instruments leave, and that it is one table's there is
 proved from the law on the span and two conditions of size. What it does not show. The law on the span. That
 a joint holds a tally. That a way and its opposite cancel. And the two conditions of size are asked: by hand,
 the law with a score never below nought does not give the table without the second. Nothing here says a
 score or a share is a probability. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheShareAScoreOnTheEightRealPartsGivesAnEffectOfTheJointOnAMixtureWithMeetingsReadAndWithMeetingsHeldOrRead
import Theorems.Thm_APFOne_the_parallelogram_law_from_a_crossing_bound_with_doubling_or_from_no_three_way_term_with_a_thing_and_its_opposite_scoring_alike_so_on_a_joint_it_gives_the_share
import Theorems.Thm_APFSib_a_tally_of_unit_ways_on_a_joint_scored_over_pairs_gives_the_joints_weight_and_a_table_that_scores_tallies_so_gives_the_share_the_far_ends_trace_rule_is_proved_of

set_option autoImplicit false

namespace APFSib.SpanThm

section General

/-- **An adding map of the real line that is bounded between nought and one scales.** -/
theorem an_adding_map_of_the_real_line_that_is_bounded_between_nought_and_one_scales
    (f : ℝ →+ ℝ) (C : ℝ) (hB : ∀ t, 0 ≤ t → t ≤ 1 → |f t| ≤ C) (t : ℝ) : f t = t * f 1 := by
  have hint : ∀ n : ℤ, f (n : ℝ) = n * f 1 := by
    intro n
    have h := map_zsmul f n (1 : ℝ)
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul] at h
    exact h
  have hg : ∀ s : ℝ, |f s - s * f 1| ≤ C + |f 1| := by
    intro s
    have hfl := Int.fract_add_floor s
    have e : f s = f (Int.fract s) + (⌊s⌋ : ℝ) * f 1 := by
      have h := map_add f (Int.fract s) (⌊s⌋ : ℝ)
      rw [hfl, hint] at h
      exact h
    have h1 : f s - s * f 1 = f (Int.fract s) - Int.fract s * f 1 := by
      rw [e]
      linear_combination (f 1) * hfl
    rw [h1]
    have h0 := Int.fract_nonneg s
    have h1' := (Int.fract_lt_one s).le
    have a := abs_le.mp (hB (Int.fract s) h0 h1')
    have b' : |Int.fract s * f 1| ≤ |f 1| := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1'
    have b := abs_le.mp b'
    exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  have hn : ∀ n : ℕ, (n : ℝ) * |f t - t * f 1| ≤ C + |f 1| := by
    intro n
    have h2 := hg ((n : ℝ) * t)
    have h3 : f ((n : ℝ) * t) = n * f t := by
      have h := map_nsmul f n t
      rw [nsmul_eq_mul, nsmul_eq_mul] at h
      exact h
    rw [h3] at h2
    have h4 : (n : ℝ) * f t - (n : ℝ) * t * f 1 = n * (f t - t * f 1) := by ring
    rw [h4, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at h2
    exact h2
  have hz : |f t - t * f 1| = 0 := by
    by_contra hne
    have hpos : 0 < |f t - t * f 1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨n, hn'⟩ := exists_nat_gt ((C + |f 1|) / |f t - t * f 1|)
    have h5 := hn n
    rw [div_lt_iff₀ hpos] at hn'
    linarith
  have h6 := abs_eq_zero.mp hz
  linarith

/-- **A score on n real parts that meets the parallelogram law, is never below nought and is not raised by
scaling down is the double sum of a symmetric table.** -/
theorem a_score_on_real_parts_that_meets_the_parallelogram_law_never_below_nought_and_not_raised_by_scaling_down_is_the_double_sum_of_a_symmetric_table
    {n : ℕ} (q : (Fin n → ℝ) → ℝ)
    (hP : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (hN : ∀ a, 0 ≤ q a)
    (hM : ∀ (t : ℝ) (a : Fin n → ℝ), 0 ≤ t → t ≤ 1 → q (t • a) ≤ q a) :
    ∃ G : Fin n → Fin n → ℝ, (∀ i j, G i j = G j i) ∧ ∀ v, q v = ∑ i, ∑ j, v i * G i j * v j := by
  obtain ⟨B, hsym, hdiag⟩ :=
    APFOne.ParallelogramThm.the_parallelogram_law_gives_a_symmetric_biadditive_form q hP
  have hb : ∀ x y, |B x y| ≤ (q x + q y) / 2 := by
    intro x y
    have h1 := hN (x + y)
    have h2 := hN (x - y)
    rw [← hdiag (x + y)] at h1
    rw [← hdiag (x - y)] at h2
    simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply] at h1 h2
    rw [hsym y x, hdiag x, hdiag y] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh : ∀ (t : ℝ) (x y : Fin n → ℝ), B (t • x) y = t * B x y := by
    intro t x y
    have hf := an_adding_map_of_the_real_line_that_is_bounded_between_nought_and_one_scales
      (AddMonoidHom.mk' (fun s : ℝ => B (s • x) y) (by
        intro a b
        simp only [add_smul, map_add, AddMonoidHom.add_apply]))
      ((q x + q y) / 2)
      (fun s h0 h1 => (hb (s • x) y).trans (by
        have h := hM s x h0 h1
        linarith)) t
    have h1 : B ((1 : ℝ) • x) y = B x y := by rw [one_smul]
    simp only [AddMonoidHom.mk'_apply] at hf
    rw [h1] at hf
    exact hf
  have hrepr : ∀ c : Fin n → ℝ, ∑ i, c i • (Pi.single i (1 : ℝ) : Fin n → ℝ) = c := by
    intro c
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hexp : ∀ (c y : Fin n → ℝ),
      B (∑ i, c i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) y = ∑ i, c i * B (Pi.single i 1) y := by
    intro c y
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => hh _ _ _
  refine ⟨fun i j => B (Pi.single i 1) (Pi.single j 1), fun i j => hsym _ _, fun v => ?_⟩
  have e1 : B v v = ∑ i, v i * B (Pi.single i 1) v := by
    have h := hexp v v
    rw [hrepr v] at h
    exact h
  have e2 : ∀ i : Fin n, B (Pi.single i 1) v = ∑ j, v j * B (Pi.single i 1) (Pi.single j 1) := by
    intro i
    have h := hexp v (Pi.single i 1)
    rw [hrepr v, hsym] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym]
  rw [← hdiag v, e1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e2 i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end General

section Shares

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.SpanShare APFSib.UnitWays APFSib.JointWays

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **The share of a score that is a table's is that table's share.** -/
theorem the_share_of_a_score_that_is_a_tables_is_that_tables_share
    (Q : (Fin 8 → ℝ) → ℝ) (G : Fin 8 → Fin 8 → ℝ) (hG : ∀ v, Q v = APFPaper5.K1.tableForm G v v) (σ : JMix) :
    (∀ x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool),
      shareOf Q σ x = scoreShare G σ x) ∧
    (∀ x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool),
      shareOfH Q σ x = scoreShareH G σ x) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold shareOf scoreShare scoreC form8
    simp only [hG]
  · unfold shareOfH scoreShareH scoreC form8
    simp only [hG]

/-- A score on the eight real parts with the three conditions that scores tallies as the pair sum is the double
sum of a table whose two entries add to c on the diagonal and to nought off it. -/
theorem a_score_on_the_span_with_the_law_and_the_tally_is_a_tables_whose_two_entries_add_to_c_on_the_diagonal
    (Q : (Fin 8 → ℝ) → ℝ)
    (hP : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, Q (coords8 (numJ n)) = pairJ g n n) :
    ∃ G : Fin 8 → Fin 8 → ℝ, (∀ v, Q v = APFPaper5.K1.tableForm G v v) ∧
      ∀ i j, G i j + G j i = if i = j then 2 * (c / 2) else 0 := by
  obtain ⟨G, _, hG⟩ :=
    a_score_on_real_parts_that_meets_the_parallelogram_law_never_below_nought_and_not_raised_by_scaling_down_is_the_double_sum_of_a_symmetric_table
      Q hP hN hM
  have hG' : ∀ v, Q v = APFPaper5.K1.tableForm G v v := hG
  have hQ := APFSib.JointTallyThm.a_table_that_scores_tallies_as_the_pair_sum_has_its_two_entries_adding_to_c_on_the_diagonal_and_nought_off_it
    G g c hz hk ho hc (fun n => (hG' (coords8 (numJ n))).symm.trans (hT n))
  refine ⟨G, hG', fun i j => ?_⟩
  rw [hQ i j]
  split_ifs <;> ring

/-- **On all eight real parts the score is c / 2 times the sum of their squares.** -/
theorem a_score_on_the_span_with_the_law_and_the_tally_is_half_of_c_times_the_sum_of_the_squares
    (Q : (Fin 8 → ℝ) → ℝ)
    (hP : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, Q (coords8 (numJ n)) = pairJ g n n) (v : Fin 8 → ℝ) :
    Q v = c / 2 * ∑ i, v i * v i := by
  obtain ⟨G, hG, hQ⟩ :=
    a_score_on_the_span_with_the_law_and_the_tally_is_a_tables_whose_two_entries_add_to_c_on_the_diagonal
      Q hP hN hM g c hz hk ho hc hT
  rw [hG v]
  exact APFSib.JointTallyThm.a_table_whose_two_entries_add_to_twice_k_on_the_diagonal_and_nought_off_it_scores_a_thing_with_itself_k_times_its_squared_size
    G (c / 2) hQ v

/-- **With c not nought, the share that score gives is the world's weight, with meetings read and with meetings
held or read.** -/
theorem the_share_of_a_score_on_the_span_with_the_law_and_the_tally_is_the_worlds_weight_with_meetings_read_and_held
    (Q : (Fin 8 → ℝ) → ℝ)
    (hP : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, Q (coords8 (numJ n)) = pairJ g n n) (hc0 : c ≠ 0) (σ : JMix) :
    (∀ x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool),
      shareOf Q σ x = APFSib.JointFrag.jointWeight σ x) ∧
    (∀ x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool),
      shareOfH Q σ x = jointWeightH σ x) := by
  obtain ⟨G, hG, hQ⟩ :=
    a_score_on_the_span_with_the_law_and_the_tally_is_a_tables_whose_two_entries_add_to_c_on_the_diagonal
      Q hP hN hM g c hz hk ho hc hT
  obtain ⟨hR, hH⟩ := the_share_of_a_score_that_is_a_tables_is_that_tables_share (A := A) (sem := sem)
    (meets := meets) (s0 := s0) Q G hG σ
  exact ⟨fun x => (hR x).trans
      (APFSib.JointTallyThm.with_meetings_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
        G (c / 2) hQ (div_ne_zero hc0 two_ne_zero) σ x),
    fun x => (hH x).trans
      (APFSib.JointTallyThm.with_meetings_held_or_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
        G (c / 2) hQ (div_ne_zero hc0 two_ne_zero) σ x)⟩

end Shares

section TheOneWorld

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.SpanShare APFSib.UnitWays APFSib.JointWays
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.PrepProg APFSib.CZResource

/-- **For the one world, the far end as ruled gives, by the trace rule, the shares of every score on the span
with the law, the two conditions of size and the tally.** -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_score_on_the_span_with_the_law_and_the_tally
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (Q : (Fin 8 → ℝ) → ℝ)
    (hP : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, Q (coords8 (numJ n)) = pairJ g n n) (hc0 : c ≠ 0) :
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        shareOf Q σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        shareOfH Q σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) := by
  obtain ⟨⟨R, hP', hK, hV⟩, ⟨RH, hPH, hKH, hVH⟩⟩ :=
    APFSib.CleanClosingThm.for_the_one_world_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four_from_the_joints_representation
      sem h0 h1 h2 h3 s0 hs0
  exact ⟨⟨R, hP', hK, hV, fun σ x =>
      ((the_share_of_a_score_on_the_span_with_the_law_and_the_tally_is_the_worlds_weight_with_meetings_read_and_held
        Q hP hN hM g c hz hk ho hc hT hc0 σ).1 x).trans (R.weight_trace σ x)⟩,
    ⟨RH, hPH, hKH, hVH, fun σ x =>
      ((the_share_of_a_score_on_the_span_with_the_law_and_the_tally_is_the_worlds_weight_with_meetings_read_and_held
        Q hP hN hM g c hz hk ho hc hT hc0 σ).2 x).trans (RH.weight_trace σ x)⟩⟩

/-- **The same with no three-way term on the span, and a thing and its opposite scoring alike, in place of the
law.** -/
theorem for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_score_on_the_span_with_no_three_way_term_and_the_tally
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (Q : (Fin 8 → ℝ) → ℝ)
    (h3w : ∀ a b d : Fin 8 → ℝ, Q (a + b + d) + Q a + Q b + Q d = Q (a + b) + Q (a + d) + Q (b + d))
    (hO : ∀ a : Fin 8 → ℝ, Q (-a) = Q a)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (g : JWay → JWay → ℝ) (c : ℝ)
    (hz : ∀ v v' : JWay, (v.1 ≠ v'.1 ∨ v.2.1 ≠ v'.2.1) → g v v' = 0)
    (hk : ∀ v v' : JWay, g (v.1, knockU v.2) (v'.1, knockU v'.2) = g v v')
    (ho : ∀ v v' : JWay, g v (v'.1, oppU v'.2) = -g v v')
    (hc : ∀ b h, g (b, h, false, false) (b, h, false, false) = c)
    (hT : ∀ n : JTally, Q (coords8 (numJ n)) = pairJ g n n) (hc0 : c ≠ 0) :
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        shareOf Q σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        shareOfH Q σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) :=
  for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_score_on_the_span_with_the_law_and_the_tally
    sem h0 h1 h2 h3 s0 hs0 Q
    (APFOne.CrossingThm.no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law
      Q h3w hO)
    hN hM g c hz hk ho hc hT hc0

end TheOneWorld

end APFSib.SpanThm
