/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_exit_ii_a_hop_is_an_executed_word_a_tick_then_a_making_the_making_succeeds_exactly_when_its_side_is_open_and_each_run_of_hops_is_nothing_or_what_its_word_leaves
title: Exit (ii), Sib's share: a hop is an executed word of the grid world, a tick then a making; the making
 succeeds exactly when its side of the relayed number is open; and each run's term in the sum over runs is
 nothing or the field its own executed word leaves
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 11:39 Pacific, "do all of these" (Sib's list of 11:36, item 2: M14, exit
 (ii)). The Auditor's still-missing list for exit (ii) (TEE_UP by the builder, 2026-12-14 07:50) names, among
 others, three items this packet answers: hop branches are not executed words; no making's success is proved; the
 per-heading families are chosen, not prepared. The grid world (rows of Def_APFPaper6_MarksOnTheGrid) is
 supplied; the hop, the run of hops and the sum over runs are packet 28's (rows 1544, 1545).
status: PROVED for the supplied grid world; research row under record 196. No claim beyond the statement.
statement: (1) After a tick, a making on side s at a place reads exactly the hop branch on that side there. (2) A
 making at the place a hop reaches, after the tick, succeeds exactly when its side of the relayed number is open.
 (3) A number that is not nought has a side open after the relay. (4) A hop whose side is open is an executed
 word, the tick then the making; it keeps one record, and leaves the hop branch as the field. (5) A hop branch
 whose side is closed is the nought field; so each branch is nought or the field its executed word leaves. (6) A
 run of hops whose makings all have their sides open is an executed word, and leaves the run's field, a number
 at the place the run reaches. (7) Such a word keeps at most one record per hop, so it is in the class when the
 capacity is at least its length. (8) Every run's term is nought or what its executed word leaves. (9) The field
 after the world's own n ticks from one place is the sum over the runs along those axes, and each run is a run of
 sides from that context whose term is nought or the field its own executed word leaves.
note: What stays chosen: the dictionary that reads a number at a place as a family of rings up to oriented
 multiplicity (rows 1544, 1545) is not derived here. Moving the world as a native fragment, binding to the
 original occupant (B29) and the supplied grid are not touched. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_ARunOfHopsAsAWordOfTheGridWorldATickThenAMakingPerHopThePlaceEachMakingIsAtAndThatEveryMakingAlongItHasItsSideOpen
import Theorems.Thm_APFSib_the_field_after_ticks_is_the_sum_over_runs_of_hops_each_run_carries_a_number_to_the_place_its_oriented_multiplicity_reaches_and_two_runs_can_cancel

set_option autoImplicit false

namespace APFSib.ExitTwo

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.MobiusOccupant.SumOverRuns

/-- 1. After a tick, a making on side `s` at a place reads exactly the hop branch on that side there. -/
theorem a_making_after_a_tick_reads_the_hop_branch (k : Fin 3) (s : Bool) (ψ : V3 → Num4) (p : V3) :
    APFPaper6.MarkWorld.partOn s (tickField k ψ p) = hop k s ψ p := by
  cases s <;> rfl

theorem a_side_is_open_in_what_keeps_that_side_as_in_the_number (s : Bool) (q : Num4) :
    APFPaper6.MarkWorld.SideOpen s (APFPaper6.MarkWorld.partOn s q) ↔ APFPaper6.MarkWorld.SideOpen s q := by
  cases s <;> exact Iff.rfl

theorem the_hop_branch_at_the_place_it_reaches (k : Fin 3) (s : Bool) (o : V3) (q : Num4) :
    hop k s (onlyAt o q) (hopPlace k s o) = APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay q) := by
  rw [a_hop_carries_a_number_at_one_place_to_one_place]
  simp [onlyAt, hopPlace]

/-- 2. A making at the place a hop reaches, after the tick, succeeds exactly when its side of the relayed number
is open. -/
theorem a_making_on_a_hop_succeeds_exactly_when_its_side_of_the_relayed_number_is_open (k : Fin 3) (s : Bool)
    (o : V3) (q : Num4) (m : Rc → Bool) :
    runs (Fr.mk (hopPlace k s o) k s) ((m, tickField k (onlyAt o q)) : St) ↔
      APFPaper6.MarkWorld.SideOpen s (APFPaper6.MarkWorld.relay q) := by
  show APFPaper6.MarkWorld.SideOpen s (tickField k (onlyAt o q) (hopPlace k s o)) ↔ _
  rw [← a_side_is_open_in_what_keeps_that_side_as_in_the_number, a_making_after_a_tick_reads_the_hop_branch,
    the_hop_branch_at_the_place_it_reaches, a_side_is_open_in_what_keeps_that_side_as_in_the_number]

/-- 3. A number that is not nought has a side open after the relay. -/
theorem a_number_not_nought_has_a_side_open_after_the_relay (q : Num4) (hq : q ≠ ⟨0, 0, 0, 0⟩) :
    APFPaper6.MarkWorld.SideOpen true (APFPaper6.MarkWorld.relay q) ∨
      APFPaper6.MarkWorld.SideOpen false (APFPaper6.MarkWorld.relay q) := by
  by_contra h
  simp only [APFPaper6.MarkWorld.SideOpen, APFPaper6.MarkWorld.relay, not_or, ne_eq, not_not] at h
  apply hq
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  ext <;> simp <;> omega

/-- 4. A hop whose side is open is an executed word: the tick, then the making at the place it reaches. The word
keeps the making's one record and leaves the hop branch as the field. -/
theorem a_hop_whose_side_is_open_is_an_executed_word_a_tick_then_a_making (g : Fin 3) (s : Bool) (o : V3)
    (q : Num4) (x : St) (hx : x.2 = onlyAt o q)
    (hs : APFPaper6.MarkWorld.SideOpen s (APFPaper6.MarkWorld.relay q)) :
    ∃ y : St, Executes step (hopWord g (hopPlace (g + 1) s o) s) x y ∧
      y.1 = Function.update x.1 (hopPlace (g + 1) s o, g + 1, s) true ∧ y.2 = hop (g + 1) s (onlyAt o q) := by
  refine ⟨made (hopPlace (g + 1) s o) (g + 1) s (x.1, tickField (g + 1) x.2), ?_, rfl, ?_⟩
  · refine Exists.intro (x.1, tickField (g + 1) x.2) (And.intro (And.intro trivial rfl) ?_)
    refine Exists.intro _ (And.intro (And.intro ?_ rfl) rfl)
    rw [hx]
    exact (a_making_on_a_hop_succeeds_exactly_when_its_side_of_the_relayed_number_is_open (g + 1) s o q x.1).2 hs
  · show onlyAt (hopPlace (g + 1) s o)
        (APFPaper6.MarkWorld.partOn s (tickField (g + 1) x.2 (hopPlace (g + 1) s o))) = _
    rw [hx, a_making_after_a_tick_reads_the_hop_branch, the_hop_branch_at_the_place_it_reaches,
      a_hop_carries_a_number_at_one_place_to_one_place]
    rfl

/-- 5. A hop branch whose side is closed is the nought field. -/
theorem a_hop_branch_whose_side_is_closed_is_nought (k : Fin 3) (s : Bool) (o : V3) (q : Num4)
    (hs : ¬ APFPaper6.MarkWorld.SideOpen s (APFPaper6.MarkWorld.relay q)) :
    hop k s (onlyAt o q) = noField := by
  rw [a_hop_carries_a_number_at_one_place_to_one_place]
  funext p
  have h0 : APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay q) = ⟨0, 0, 0, 0⟩ := by
    cases s <;>
    · simp only [APFPaper6.MarkWorld.SideOpen, not_or, ne_eq, not_not] at hs
      apply Num4.ext <;> simp [APFPaper6.MarkWorld.partOn, hs.1, hs.2]
  simp only [onlyAt, noField, h0, ite_self]

/-- 5'. So each hop branch from one place is nought or the field its executed word leaves; and the tick's field
is the sum of the two branches (row 1545). -/
theorem the_tick_from_one_place_is_two_branches_each_nought_or_what_its_executed_word_leaves (g : Fin 3) (o : V3)
    (q : Num4) (x : St) (hx : x.2 = onlyAt o q) :
    tickField (g + 1) (onlyAt o q) = hop (g + 1) true (onlyAt o q) + hop (g + 1) false (onlyAt o q) ∧
    ∀ s : Bool, hop (g + 1) s (onlyAt o q) = noField ∨
      ∃ y : St, Executes step (hopWord g (hopPlace (g + 1) s o) s) x y ∧ y.2 = hop (g + 1) s (onlyAt o q) := by
  refine ⟨a_tick_is_the_sum_of_its_two_hops _ _, fun s => ?_⟩
  by_cases hs : APFPaper6.MarkWorld.SideOpen s (APFPaper6.MarkWorld.relay q)
  · obtain ⟨y, hy, -, hy2⟩ := a_hop_whose_side_is_open_is_an_executed_word_a_tick_then_a_making g s o q x hx hs
    exact Or.inr ⟨y, hy, hy2⟩
  · exact Or.inl (a_hop_branch_whose_side_is_closed_is_nought _ s o q hs)

/-- 6. A run of hops whose makings all have their sides open is an executed word of the grid world, and leaves
the run's field. -/
theorem a_run_of_hops_with_every_side_open_is_an_executed_word (ss : List Bool) :
    ∀ (g : Fin 3) (o : V3) (q : Num4) (x : St), x.2 = onlyAt o q → AllOpen g q ss →
      ∃ y : St, Executes step (runWord g o ss).2 x y ∧ y.2 = runField (runOf g ss) (onlyAt o q) := by
  induction ss with
  | nil =>
    intro g o q x hx _
    exact ⟨x, rfl, hx⟩
  | cons s ss ih =>
    intro g o q x hx hall
    obtain ⟨hs, hrest⟩ := hall
    obtain ⟨y2, hy2, -, hy2f⟩ := a_hop_whose_side_is_open_is_an_executed_word_a_tick_then_a_making g s o q x hx hs
    have hy2f' : y2.2 = onlyAt (hopPlace (g + 1) s o)
        (APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay q)) := by
      rw [hy2f, a_hop_carries_a_number_at_one_place_to_one_place]; rfl
    obtain ⟨z, hz, hzf⟩ := ih (g + 1) (hopPlace (g + 1) s o) _ y2 hy2f' hrest
    obtain ⟨y1, hy1, y2', hy2', hnil⟩ := hy2
    have hnil' : y2' = y2 := hnil
    subst hnil'
    refine ⟨z, Exists.intro y1 (And.intro hy1 (Exists.intro y2' (And.intro hy2' hz))), ?_⟩
    rw [hzf]
    show _ = runField (runOf (g + 1) ss) (hop (g + 1) s (onlyAt o q))
    rw [a_hop_carries_a_number_at_one_place_to_one_place]
    rfl

/-- 6'. The field such a word leaves is a number at the place the run reaches. -/
theorem a_run_of_hops_with_every_side_open_leaves_a_number_where_the_run_reaches (ss : List Bool) (g : Fin 3)
    (o : V3) (q : Num4) (x : St) (hx : x.2 = onlyAt o q) (hall : AllOpen g q ss) :
    ∃ y : St, Executes step (runWord g o ss).2 x y ∧
      y.2 = onlyAt (reach (runOf g ss) o) (carried (runOf g ss) q) := by
  obtain ⟨y, hy, hyf⟩ := a_run_of_hops_with_every_side_open_is_an_executed_word ss g o q x hx hall
  exact ⟨y, hy, hyf.trans (a_run_of_hops_carries_a_number_at_one_place_to_the_place_it_reaches _ _ _)⟩

/-- 7. A run's word keeps at most one record per hop. -/
theorem a_runs_word_keeps_at_most_one_record_per_hop (g0 : Fin 3) (ss : List Bool) :
    ∀ (g : Fin 3) (o : V3),
      (keptByFragments (Rec := fun _ => Rc) keptFrag g0 (runWord g o ss).2).card ≤ ss.length := by
  induction ss with
  | nil =>
    intro g o
    show (keptByFragments (Rec := fun _ => Rc) keptFrag g0 (Word.nil g : Word Fr g g)).card ≤ 0
    simp [keptByFragments]
  | cons s ss ih =>
    intro g o
    show (keptFrag g0 g (g + 1) (Fr.tick g) ∪ (keptFrag g0 (g + 1) (g + 1)
      (Fr.mk (hopPlace (g + 1) s o) (g + 1) s) ∪ keptByFragments (Rec := fun _ => Rc) keptFrag g0
        (runWord (g + 1) (hopPlace (g + 1) s o) ss).2)).card ≤ (s :: ss).length
    have h := ih (g + 1) (hopPlace (g + 1) s o)
    simp only [keptFrag, kf, Finset.empty_union, List.length_cons]
    calc _ ≤ ({(hopPlace (g + 1) s o, g + 1, s)} : Finset Rc).card + _ := Finset.card_union_le _ _
      _ ≤ 1 + ss.length := by simp only [Finset.card_singleton]; omega
      _ = ss.length + 1 := by omega

/-- 7'. So such a word is in the class when the capacity is at least its length. -/
theorem a_run_of_hops_with_every_side_open_is_in_the_class (C : NNReal) (ss : List Bool) (g : Fin 3) (o : V3)
    (q : Num4) (x : St) (hx : x.2 = onlyAt o q) (hall : AllOpen g q ss) (hC : (ss.length : NNReal) ≤ C) :
    InClass C g x (runWord g o ss) := by
  obtain ⟨y, hy, -⟩ := a_run_of_hops_with_every_side_open_is_an_executed_word ss g o q x hx hall
  refine ⟨⟨y, hy⟩, ?_⟩
  show ((keptByFragments (Rec := fun _ => Rc) keptFrag g (runWord g o ss).2).card : NNReal) ≤ C
  exact le_trans (Nat.cast_le.mpr (a_runs_word_keeps_at_most_one_record_per_hop g ss g o)) hC

theorem a_run_of_hops_keeps_the_nought_field_nought (r : List (Fin 3 × Bool)) : runField r noField = noField := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    show runField r (hop h.1 h.2 noField) = noField
    have : hop h.1 h.2 noField = noField := by
      funext p
      exact nothing_stays_nothing h.2
    rw [this, ih]

/-- 8. Every run's term is nought or the field its executed word leaves. -/
theorem every_runs_term_is_nought_or_what_its_executed_word_leaves (ss : List Bool) :
    ∀ (g : Fin 3) (o : V3) (q : Num4) (x : St), x.2 = onlyAt o q →
      runField (runOf g ss) (onlyAt o q) = noField ∨
        ∃ y : St, Executes step (runWord g o ss).2 x y ∧ y.2 = runField (runOf g ss) (onlyAt o q) := by
  intro g o q x hx
  by_cases hall : AllOpen g q ss
  · exact Or.inr (a_run_of_hops_with_every_side_open_is_an_executed_word ss g o q x hx hall)
  · left
    clear hx x
    induction ss generalizing g o q with
    | nil => exact absurd trivial hall
    | cons s ss ih =>
      show runField (runOf (g + 1) ss) (hop (g + 1) s (onlyAt o q)) = noField
      by_cases hs : APFPaper6.MarkWorld.SideOpen s (APFPaper6.MarkWorld.relay q)
      · rw [a_hop_carries_a_number_at_one_place_to_one_place]
        exact ih (g + 1) _ _ (fun h => hall ⟨hs, h⟩)
      · rw [a_hop_branch_whose_side_is_closed_is_nought _ s o q hs, a_run_of_hops_keeps_the_nought_field_nought]

theorem the_runs_along_the_worlds_ticks_are_runs_of_sides (n : ℕ) :
    ∀ (g : Fin 3), ∀ r ∈ runsAlong (axesFrom g n), ∃ ss : List Bool, ss.length = n ∧ r = runOf g ss := by
  induction n with
  | zero => intro g r hr; simp [axesFrom, runsAlong] at hr; exact ⟨[], rfl, by simp [hr, runOf]⟩
  | succ n ih =>
    intro g r hr
    simp only [axesFrom, runsAlong, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · obtain ⟨ss, hl, rfl⟩ := ih (g + 1) r' hr'
      exact ⟨true :: ss, by simp [hl], rfl⟩
    · obtain ⟨ss, hl, rfl⟩ := ih (g + 1) r' hr'
      exact ⟨false :: ss, by simp [hl], rfl⟩

/-- 9. The field after the world's own `n` ticks from one place is the sum over the runs along those axes; and
each run is a run of sides from that context whose term is nought or the field its own executed word leaves. -/
theorem the_field_after_the_worlds_ticks_is_a_sum_over_runs_each_nought_or_what_its_executed_word_leaves
    (g : Fin 3) (n : ℕ) (o : V3) (q : Num4) (x : St) (hx : x.2 = onlyAt o q) :
    ticks (axesFrom g n) (onlyAt o q) = ((runsAlong (axesFrom g n)).map (fun r => runField r (onlyAt o q))).sum ∧
    ∀ r ∈ runsAlong (axesFrom g n), ∃ ss : List Bool, ss.length = n ∧ r = runOf g ss ∧
      (runField r (onlyAt o q) = noField ∨
        ∃ y : St, Executes step (runWord g o ss).2 x y ∧ y.2 = runField r (onlyAt o q)) := by
  refine ⟨the_field_after_ticks_is_the_sum_over_runs _ _, fun r hr => ?_⟩
  obtain ⟨ss, hl, rfl⟩ := the_runs_along_the_worlds_ticks_are_runs_of_sides n g r hr
  exact ⟨ss, hl, rfl, every_runs_term_is_nought_or_what_its_executed_word_leaves ss g o q x hx⟩

end APFSib.ExitTwo
