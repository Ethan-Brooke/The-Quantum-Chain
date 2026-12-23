/-
name: APFSib_by_that_rule_on_the_list_of_a_trials_own_completed_runs_each_answer_comes_in_its_share_of_whole_bills_in_any_order_and_whatever_is_owed_at_the_start
title: By that rule, on the list of a trial's own completed runs, each answer comes in its share of whole bills, in any order and whatever is owed at the start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, a trial's own completed runs give how often each answer comes, Closet 6d9691890, 22 December 2026, on the author's word to him of 18:14, "Yes", to building a real trial's
 marks from the occupant's own rings; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 One preparation, one apparatus, one branch to each answer.
 1. the_net_is_the_bill: for each answer, the drawn less the undrawn outputs of its completed runs, at half of eps each, is what its branch pays, `ownScore`.
 2. the_share_is_the_net, nets_and_share: so its share is its drawn less undrawn over that of all.
 3. out_of_its_own_runs: by the rule of the row before, each answer comes, of all the comings, as often as the trace rule. however_it_is_settled: so it does for any way of
    settling that keeps the books.
note: That an answer comes when one of its outputs is drawn and nothing is owed to it is a reading, and is not ruled. The list tests an answer's runs against that answer's own ends,
 every one against every one, as its bill is counted: the square comes in there, as Sib says. How far the answers scatter is not settled. No probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_TheListOfATrialsOwnCompletedRunsOutputByOutput
import Theorems.Thm_APFSib_going_through_a_list_of_drawn_and_undrawn_entries_over_and_over_with_undrawn_ones_owed_each_answer_comes_in_the_share_of_its_drawn_less_undrawn
import Definitions.Def_APFSib_AnAccountOfEntriesDrawnAndUndrawnWhatIsOwedAndWhatComes

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k n : ℕ}

theorem net_append (A B : List (Fin k × Bool)) (o : Fin k) : net (A ++ B) o = net A o + net B o := by simp [net]

theorem net_flatMap {α : Type*} (l : List α) (f : α → List (Fin k × Bool)) (o : Fin k) : net (l.flatMap f) o = (l.map fun a => net (f a) o).sum := by
  induction l with
  | nil => simp [net]
  | cons a l ih => rw [List.flatMap_cons, net_append, ih, List.map_cons, List.sum_cons]

theorem net_readOff (o o' : Fin k) (Z : List (Outs n)) : net (readOff o Z) o' = if o = o' then ∑ i, oriented Z i else 0 := by
  induction Z with
  | nil => simp [readOff, net, oriented]
  | cons z Z ih =>
      have h : net (readOff o (z :: Z)) o' = net ((List.finRange n).flatMap fun r => [(o, z (r, false)), (o, z (r, true))]) o' + net (readOff o Z) o' := by
        rw [readOff, List.flatMap_cons, net_append]; rfl
      rw [h, ih, net_flatMap]
      have e : ∀ i, oriented (z :: Z) i = (if z i then 1 else -1) + oriented Z i := fun i => by simp [oriented]
      split_ifs with q
      · simp only [e, Finset.sum_add_distrib]
        congr 1
        rw [Fintype.sum_prod_type, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [net, worth, q, add_comm]
      · simp [net, worth, q]

/-- What the account comes to, for an answer, is the drawn less the undrawn of its own completed runs. -/
theorem net_account (T : Outs n → List (Hold n)) (S : Fin k → Branch n) (P : List (Outs n)) (o : Fin k) :
    net (accountOf T S P) o = ∑ i, oriented (endsOf T (endsAfter (S o) P) (S o) P) i := by
  rw [accountOf, net_flatMap, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  simp [net_readOff]

variable (eps : ℝ) (heps : 0 < eps)

/-- **54. It is the bill.** Half of `eps`, for each mark that is left. -/
theorem the_net_is_the_bill (T : Outs n → List (Hold n)) (S : Fin k → Branch n) (P : List (Outs n)) (o : Fin k) :
    eps / 2 * (net (accountOf T S P) o : ℝ) = ownScore eps T (S o) P := by
  rw [net_account, ownScore, runScore, familyReading]; push_cast; ring

variable (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

section onetrial

variable {g : ℕ} (P : Prep g) (M : Full eps (T g) k)

include heps hT in
theorem reference_pays : 0 < ownScore eps (T g) (reference g M.L) P.1 := by
  have den : paid eps (T g) (reference g M.L) (alone P).1 = eps * (M.L ^ 2 * (outerOf (alone P).1).trace.re) := by
    rw [paid_eq eps (T g) (hT g), reference_num, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, mul_smul_comm, trace_smul, mul_one,
      Complex.smul_re, star_trivial, smul_eq_mul]; ring
  have e : paid eps (T g) (reference g M.L) (alone P).1 = ownScore eps (T g) (reference g M.L) P.1 := by simp [paid, alone]
  rw [← e, den]
  have := outerOf_big (alone P).2
  have L0 : (0 : ℝ) < M.L := by exact_mod_cast M.hL
  positivity

include heps hT in
/-- **55. The share is the net,** over what the runs that do nothing come to. -/
theorem the_share_is_the_net (o : Fin k) :
    M.of eps (T g) P o = (net (accountOf (T g) M.S P.1) o : ℝ) / (2 / eps * ownScore eps (T g) (reference g M.L) P.1) := by
  have h : M.of eps (T g) P o = ownScore eps (T g) (M.S o) P.1 / ownScore eps (T g) (reference g M.L) P.1 := by
    show share eps (T g) 1 M.L [M.S o] [P.1] = _
    simp [share, paid]
  have b := the_net_is_the_bill eps (T g) M.S P.1 o
  have e0 := heps.ne'
  have r0 := (reference_pays eps heps T hT P M).ne'
  rw [h, ← b]; field_simp

include heps hT in
theorem net_nonneg (o : Fin k) : 0 ≤ net (accountOf (T g) M.S P.1) o := by
  have h := the_share_is_the_net eps heps T hT P M o
  have d : 0 < 2 / eps * ownScore eps (T g) (reference g M.L) P.1 := mul_pos (div_pos two_pos heps) (reference_pays eps heps T hT P M)
  have p : 0 ≤ M.of eps (T g) P o := by
    rw [of_vec eps heps (T g) (hT g)]
    exact div_nonneg (Complex.le_def.1 (dotProduct_star_self_nonneg _)).1 (Complex.le_def.1 (dotProduct_star_self_nonneg _)).1
  rw [h, le_div_iff₀ d, zero_mul] at p
  exact_mod_cast p

include heps hT in
theorem nets_and_share : ∑ o, net (accountOf (T g) M.S P.1) o ≠ 0 ∧
    ∀ o, (net (accountOf (T g) M.S P.1) o : ℝ) / ∑ o', (net (accountOf (T g) M.S P.1) o' : ℝ) = M.of eps (T g) P o := by
  have d : 0 < 2 / eps * ownScore eps (T g) (reference g M.L) P.1 := mul_pos (div_pos two_pos heps) (reference_pays eps heps T hT P M)
  have one : ∑ o, M.of eps (T g) P o = 1 := M.all (alone P)
  have s : ∑ o', (net (accountOf (T g) M.S P.1) o' : ℝ) = 2 / eps * ownScore eps (T g) (reference g M.L) P.1 := by
    simp only [the_share_is_the_net eps heps T hT P M] at one
    rwa [← Finset.sum_div, div_eq_one_iff_eq d.ne'] at one
  refine ⟨fun z => d.ne' (by rw [← s]; exact_mod_cast z), fun o => by rw [s, the_share_is_the_net eps heps T hT P M]⟩

include heps hT in
/-- **56. Out of its own completed runs.** Go through a trial's account in any order, over and over, with whatever is owed at the start.
Of all the comings, each answer has its share, and that is the trace rule. -/
theorem out_of_its_own_runs (A : List (Fin k × Bool)) (order : A.Perm (accountOf (T g) M.S P.1)) (d₀ : Fin k → ℕ) :
    ∃ hA : 0 < A.length, ∀ o, Filter.Tendsto
      (fun N : ℕ => (comings (coming A hA d₀) (some o) N : ℝ) / ∑ o', (comings (coming A hA d₀) (some o') N : ℝ)) Filter.atTop
      (𝓝 (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re) := by
  obtain ⟨G, sh⟩ := nets_and_share eps heps T hT P M
  have same := fun o => net_of_any_order order o
  have hA : 0 < A.length := by
    rw [List.length_pos_iff]; rintro rfl
    exact G (Finset.sum_eq_zero fun o _ => by rw [← same o]; simp [net])
  refine ⟨hA, fun o => ?_⟩
  have h := of_all_the_comings A hA d₀ (fun o => by rw [same]; exact net_nonneg eps heps T hT P M o) (by simp only [same]; exact G) o
  simp only [same, sh] at h
  rwa [show M.of eps (T g) P o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re from
    (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1] at h

include heps hT in
/-- **57. However it is settled.** Let the answers of a trial come in any way at all, so long as the books are kept: an answer's comings are
the drawn outputs of its own completed runs less the undrawn ones, but for so many still to settle. Then each has its share. -/
theorem however_it_is_settled (A : List (Fin k × Bool)) (order : A.Perm (accountOf (T g) M.S P.1)) (hA : 0 < A.length)
    (x : ℕ → Option (Fin k)) (C : ℝ) (books : ∀ o N, |(comings x (some o) N : ℝ) - tally A hA o N| ≤ C) (o : Fin k) :
    Filter.Tendsto (fun N : ℕ => (comings x (some o) N : ℝ) / ∑ o', (comings x (some o') N : ℝ)) Filter.atTop
      (𝓝 (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re) := by
  obtain ⟨G, sh⟩ := nets_and_share eps heps T hT P M
  have same := fun o => net_of_any_order order o
  have h := any_way_of_settling A hA x C books (by simp only [same]; exact G) o
  simp only [same, sh] at h
  rwa [show M.of eps (T g) P o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re from
    (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1] at h

end onetrial

end APFSib.ClosingOnTheOccupant
