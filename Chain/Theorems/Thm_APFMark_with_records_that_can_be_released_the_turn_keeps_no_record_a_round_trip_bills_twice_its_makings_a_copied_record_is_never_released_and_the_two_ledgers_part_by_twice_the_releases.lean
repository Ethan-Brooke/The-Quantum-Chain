/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_with_records_that_can_be_released_the_turn_keeps_no_record_a_round_trip_bills_twice_its_makings_a_copied_record_is_never_released_and_the_two_ledgers_part_by_twice_the_releases
title: In a world where records can be released: the turn keeps no record and bills nought, a making then a release comes back and bills two, a record copied beyond reach stays kept along every word, a word that comes back bills twice its makings, and the holding ledger and the change ledger part by exactly twice the releases
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 18:33 Pacific time: "Check in with sub and proceed", after his
 ruling of 18:32 on release. Work item W1 of Sib's plan, first step: the second ledger, where a record is
 released.
status: Every statement is about the SUPPLIED world of
 Def_APFMark_AWorldWithATurnThatKeepsNoRecordAMakingAReleaseAndACopyBeyondReach. Nothing is derived from
 the inputs, and the declared forms are not checked of this world.
statement: in words.
 1. The turn changes no record and no copy and bills nought; four turns bring the signs back.
 2. A making of a record not kept, then its release, brings the state back and bills two.
 3. A record kept and copied beyond reach is kept and copied at the end of every word that runs.
 4. Along every word that runs, the holding ledger rises by the makings less the releases.
 5. Along a word with no release, the holding ledger never falls and rises by the makings.
 6. Along every word, the change ledger less the turns is the rise of the holding ledger plus twice the
    releases plus the copies.
 7. A word that comes back to its start has as many releases as makings, no copy, and bills twice its
    makings.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_AWorldWithATurnThatKeepsNoRecordAMakingAReleaseAndACopyBeyondReach
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFMark.Release

variable {R : Type} [DecidableEq R]

theorem count_update [Fintype R] (f : R → Bool) (a : R) (b : Bool) :
    (∑ r, (if Function.update f a b r = true then (1 : ℤ) else 0)) =
      (∑ r, (if f r = true then (1 : ℤ) else 0)) - (if f a = true then 1 else 0) +
        (if b = true then 1 else 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ (fun r => if f r = true then (1 : ℤ) else 0) (Finset.mem_univ a)]
  have e : (∑ r ∈ Finset.univ.erase a, (if Function.update f a b r = true then (1 : ℤ) else 0)) =
      ∑ r ∈ Finset.univ.erase a, (if f r = true then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl (fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)])
  rw [e, Function.update_self]
  linarith

/-- 1. The turn changes no record and no copy and bills nought; four turns bring the signs back. -/
theorem the_turn_keeps_no_record_and_bills_nought (x : St R) :
    step x .turn = some ⟨turn x.held, x.kept, x.far⟩ ∧ bill (Move.turn : Move R) = 0 ∧
      turn (turn (turn (turn x.held))) = x.held := by
  refine ⟨rfl, rfl, ?_⟩
  rcases x.held with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- 2. A making then its release brings the state back and bills two. -/
theorem a_making_then_its_release_comes_back_and_bills_two (x : St R) (r : R)
    (hk : x.kept r = false) (hf : x.far r = false) :
    run x [.make r, .release r] = some x ∧ billOf [Move.make r, Move.release r] = 2 := by
  refine ⟨?_, rfl⟩
  rcases x with ⟨h, k, f⟩
  simp only at hk hf
  simp only [run, step, hk, if_true, Option.bind_some, Function.update_self, hf, and_self]
  congr
  funext s
  by_cases hs : s = r
  · subst hs; simp [hk]
  · simp [hs]

theorem step_keeps_a_copied_record (x y : St R) (m : Move R) (r : R)
    (h : x.kept r = true ∧ x.far r = true) (hs : step x m = some y) :
    y.kept r = true ∧ y.far r = true := by
  cases m with
  | turn => simp [step] at hs; subst hs; exact h
  | make s =>
      simp only [step] at hs
      split at hs
      · cases hs
        by_cases e : r = s
        · subst e; simp_all
        · simp [e, h]
      · cases hs
  | release s =>
      simp only [step] at hs
      split at hs
      · cases hs
        by_cases e : r = s
        · subst e; simp_all
        · simp [e, h]
      · cases hs
  | copyOut s =>
      simp only [step] at hs
      split at hs
      · cases hs
        by_cases e : r = s
        · subst e; simp_all
        · simp [e, h]
      · cases hs

/-- 3. A record kept and copied beyond reach stays kept and copied along every word. -/
theorem a_record_copied_beyond_reach_is_never_released (w : List (Move R)) :
    ∀ (x y : St R) (r : R), x.kept r = true ∧ x.far r = true → run x w = some y →
      y.kept r = true ∧ y.far r = true := by
  induction w with
  | nil => intro x y r h hr; simp [run] at hr; subst hr; exact h
  | cons m ms ih =>
      intro x y r h hr
      simp only [run] at hr
      cases hz : step x m with
      | none => simp [hz] at hr
      | some z =>
          simp [hz] at hr
          exact ih z y r (step_keeps_a_copied_record x z m r h hz) hr

theorem step_counts [Fintype R] (x y : St R) (m : Move R) (hs : step x m = some y) :
    heldCount y = heldCount x + (nMake [m] : ℤ) - nRelease [m] ∧
      farCount y = farCount x + (nCopy [m] : ℤ) := by
  cases m with
  | turn => simp [step] at hs; subst hs; simp [heldCount, farCount, nMake, nRelease, nCopy]
  | make s =>
      simp only [step] at hs
      split at hs
      · rename_i hk
        cases hs
        refine ⟨?_, by simp [farCount, nCopy]⟩
        simp only [heldCount, nMake, nRelease]
        rw [count_update]; simp [hk]
      · cases hs
  | release s =>
      simp only [step] at hs
      split at hs
      · rename_i hk
        cases hs
        refine ⟨?_, by simp [farCount, nCopy]⟩
        simp only [heldCount, nMake, nRelease]
        rw [count_update]; simp [hk.1]
      · cases hs
  | copyOut s =>
      simp only [step] at hs
      split at hs
      · rename_i hk
        cases hs
        refine ⟨by simp [heldCount, nMake, nRelease], ?_⟩
        simp only [farCount, nCopy]
        rw [count_update]; simp [hk.2]
      · cases hs

omit [DecidableEq R] in
theorem counts_cons (m : Move R) (ms : List (Move R)) :
    nMake (m :: ms) = nMake [m] + nMake ms ∧ nRelease (m :: ms) = nRelease [m] + nRelease ms ∧
      nCopy (m :: ms) = nCopy [m] + nCopy ms ∧ billOf (m :: ms) = bill m + billOf ms := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases m <;> simp [nMake, nRelease, nCopy, billOf] <;> omega

/-- 4. Along every word that runs, the holding ledger rises by the makings less the releases, and the
count of copies by the copies. -/
theorem the_holding_ledger_rises_by_the_makings_less_the_releases [Fintype R] (w : List (Move R)) :
    ∀ (x y : St R), run x w = some y →
      heldCount y = heldCount x + (nMake w : ℤ) - nRelease w ∧ farCount y = farCount x + (nCopy w : ℤ) := by
  induction w with
  | nil => intro x y h; simp [run] at h; subst h; simp [nMake, nRelease, nCopy]
  | cons m ms ih =>
      intro x y hr
      simp only [run] at hr
      cases hz : step x m with
      | none => simp [hz] at hr
      | some z =>
          simp [hz] at hr
          obtain ⟨h1, h2⟩ := step_counts x z m hz
          obtain ⟨i1, i2⟩ := ih z y hr
          obtain ⟨c1, c2, c3, _⟩ := counts_cons m ms
          rw [c1, c2, c3]; push_cast
          constructor <;> linarith

/-- 5. Along a word with no release the holding ledger never falls and rises by the makings. -/
theorem with_no_release_the_holding_ledger_never_falls [Fintype R] (w : List (Move R)) (x y : St R)
    (hr : run x w = some y) (h0 : nRelease w = 0) :
    heldCount y = heldCount x + nMake w ∧ heldCount x ≤ heldCount y := by
  obtain ⟨h, _⟩ := the_holding_ledger_rises_by_the_makings_less_the_releases w x y hr
  rw [h0] at h; push_cast at h
  constructor <;> linarith [Int.natCast_nonneg (nMake w)]

omit [DecidableEq R] in
theorem bill_split (w : List (Move R)) : billOf w = nMake w + nRelease w + nCopy w := by
  induction w with
  | nil => rfl
  | cons m ms ih =>
      obtain ⟨c1, c2, c3, c4⟩ := counts_cons m ms
      rw [c1, c2, c3, c4, ih]
      cases m <;> simp [bill, nMake, nRelease, nCopy] <;> omega

/-- 6. The change ledger is the rise of the holding ledger plus twice the releases plus the copies. -/
theorem the_two_ledgers_part_by_twice_the_releases [Fintype R] (w : List (Move R)) (x y : St R)
    (hr : run x w = some y) :
    (billOf w : ℤ) = (heldCount y - heldCount x) + 2 * nRelease w + nCopy w := by
  obtain ⟨h, _⟩ := the_holding_ledger_rises_by_the_makings_less_the_releases w x y hr
  rw [bill_split]; push_cast; linarith

/-- 7. A word that comes back has as many releases as makings, no copy, and bills twice its makings. -/
theorem a_word_that_comes_back_bills_twice_its_makings [Fintype R] (w : List (Move R)) (x : St R)
    (hr : run x w = some x) :
    nRelease w = nMake w ∧ nCopy w = 0 ∧ billOf w = 2 * nMake w := by
  obtain ⟨h1, h2⟩ := the_holding_ledger_rises_by_the_makings_less_the_releases w x x hr
  have a : nRelease w = nMake w := by omega
  have b : nCopy w = 0 := by omega
  refine ⟨a, b, ?_⟩
  rw [bill_split, a, b]; omega

end APFMark.Release
