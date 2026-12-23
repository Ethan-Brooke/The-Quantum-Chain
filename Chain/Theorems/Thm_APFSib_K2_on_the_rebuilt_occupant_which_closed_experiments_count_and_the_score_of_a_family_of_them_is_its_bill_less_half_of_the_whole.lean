/-
name: APFSib_K2_on_the_rebuilt_occupant_which_closed_experiments_count_and_the_score_of_a_family_of_them_is_its_bill_less_half_of_the_whole
title: K2 on the rebuilt occupant: which closed experiments count, and the score of a family of them is its bill less half of the whole
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A process can follow every preparation exactly when it keeps no record; it is then one hold.
 2. With two or more rings read against ring 0, such a process carries families that read alike to families that read alike exactly when it leaves
    ring 0 in its place, and then it does what a run of knocks and exchanges does.
 3. The score of a family of tests, runs and preparations is read off the numbers of the three. With nothing between it is K1's merged score.
 4. Each completed experiment is one run of the context, inside the capacity, and its score is its bill less half of the whole bill.
note: Sib: research, not reviewed. Only the rebuilt occupant. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ARunAsHoldsWhatRespectsMergingAndTheScoreOfAFamilyOfTestsRunsAndPreparations
import Theorems.Thm_APFSib_merging_as_families_side_by_side_with_no_record_of_which_was_which_and_K1_as_Paper_5_asks_it_on_the_merged_score_run_on_the_rebuilt_occupant
import Definitions.Def_APFSib_AFamilyOfReadingsReadThroughItsOrientedMultiplicityAndTheScoreOfTwoFamiliesMerged

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

variable {n : ℕ}

/-- Holds are one to one on outputs, and reach every outputs. -/
theorem a_hold_reaches_every_outputs {k : ℕ} (h : Hold k) (v : Outs k) : ∃ o, h.act o = v := by
  refine ⟨fun p => xor (v (h.σ.symm p.1, xor p.2 (h.b (h.σ.symm p.1))))
    (xor (h.c (h.σ.symm p.1)) (xor p.2 (h.b (h.σ.symm p.1)) && h.b (h.σ.symm p.1))), funext fun p => ?_⟩
  obtain ⟨r, x⟩ := p
  simp only [Hold.act, mono, Equiv.symm_apply_apply]
  cases h.b r <;> cases h.c r <;> cases x <;> simp

variable (m : Made)

theorem a_word_that_draws_fails_somewhere : ∀ {a b : ℕ} (w : Word Fr a b), (drawn w).Nonempty →
    ∃ v : Outs (a + 1), ∀ x : StM m a, m.outs a x.1 = v → x.2 = ∅ → ¬∃ y, Executes (stepM m) w x y
  | _, _, Word.nil _, h => absurd h (by simp [drawn])
  | _, _, Word.cons (Fr.hold h) w, hw => by
      obtain ⟨v, hv⟩ := a_word_that_draws_fails_somewhere w hw
      obtain ⟨o, ho⟩ := a_hold_reaches_every_outputs h v
      refine ⟨o, fun x hx hb => ?_⟩
      rintro ⟨y, z, ⟨hz, _⟩, e⟩
      refine hv z ?_ (by rw [hz]; exact hb) ⟨y, e⟩
      rw [hz]; show m.outs _ (m.act _ h x.1) = v
      rw [m.acts, hx, ho]
  | _, _, Word.cons (Fr.draw o) w, _ => by
      refine ⟨place fun _ => false, fun x hx _ => ?_⟩
      rintro ⟨y, z, ⟨_, ht⟩, _⟩
      rw [hx, every_combination_is_held] at ht
      exact absurd ht (by simp)

theorem a_word_that_draws_nothing_runs : ∀ {a b : ℕ} (w : Word Fr a b), drawn w = ∅ → ∀ x : StM m a, x.2 = ∅ →
    ∃ y : StM m b, Executes (stepM m) w x y ∧ y.2 = ∅
  | _, _, Word.nil _, _, x, hx => ⟨x, rfl, hx⟩
  | _, _, Word.cons (Fr.hold h) w, hw, x, hx => by
      obtain ⟨y, hy, e⟩ := a_word_that_draws_nothing_runs w hw (m.act _ h x.1, x.2) hx
      exact ⟨y, ⟨_, ⟨rfl, fun o ho => by rw [hx] at ho; exact absurd ho (Finset.notMem_empty o)⟩, hy⟩, e⟩
  | _, _, Word.cons (Fr.draw o) w, hw, _, _ => absurd hw (Finset.insert_ne_empty _ _)

/-- **1. The closed experiments, proved and not chosen.** A process of the context can follow every preparation exactly
when it keeps no record; and then it ends with no record kept, so another can follow it. -/
theorem a_process_follows_every_preparation_exactly_when_it_keeps_no_record (w : Word Fr n n) :
    ((∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepM m) w x y) ↔ resource n ⟨n, w⟩ = ∅) ∧
      (resource n ⟨n, w⟩ = ∅ → ∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepM m) w x y ∧ y.2 = ∅) := by
  have r : resource n ⟨n, w⟩ = ∅ ↔ drawn w = ∅ := by
    unfold resource; rw [kept_is_drawn, Finset.image_eq_empty]
  rw [r]
  refine ⟨⟨fun h => ?_, fun h x hx => ?_⟩, a_word_that_draws_nothing_runs m w⟩
  · by_contra hne
    obtain ⟨v, hv⟩ := a_word_that_draws_fails_somewhere m w (Finset.nonempty_iff_ne_empty.2 hne)
    obtain ⟨x, hx⟩ := m.every n v
    exact hv (x, ∅) hx rfl (h (x, ∅) rfl)
  · obtain ⟨y, hy, _⟩ := a_word_that_draws_nothing_runs m w h x hx
    exact ⟨y, hy⟩

theorem doneTo_append (l l' : List (Hold n)) (o : Outs n) : doneTo (l ++ l') o = doneTo l' (doneTo l o) := by
  simp [doneTo, List.foldl_append]

theorem holdOf_does (k : RMove n) (o : Outs n) : phases ((holdOf k).act o) = rmat k *ᵥ phases o := by
  cases k with
  | knock k => rw [holdOf, Hold.act, phases_mono, diag_P_one_knock]; rfl
  | exch σ => rw [holdOf, Hold.act, phases_mono, diag_P_exch]; rfl

/-- **2. A closed run does to every reading what its matrix does to the reading's number.** -/
theorem a_run_does_what_its_matrix_does (w : List (RMove n)) (o : Outs n) :
    phases (doneTo (holdsOf w) o) = ract w *ᵥ phases o := by
  induction w with
  | nil => simp [holdsOf, doneTo, ract]
  | cons k w ih =>
      rw [holdsOf, doneTo_append]
      show phases ((holdOf k).act _) = _
      rw [holdOf_does, ih, ract, Matrix.mulVec_mulVec]

theorem phases_tell_all {o o' : Outs n} (h : phases o = phases o') : o = o' := by
  have key : ∀ a b c d : Bool, ph a b = ph c d → a = c ∧ b = d := by
    intro a b c d e
    have re := congrArg Complex.re e
    have im := congrArg Complex.im e
    cases a <;> cases b <;> cases c <;> cases d <;> simp [ph] at re im ⊢ <;> linarith
  funext p; obtain ⟨r, x⟩ := p
  obtain ⟨h0, h1⟩ := key _ _ _ _ (congrFun h r)
  cases x
  · exact h0
  · exact h1

theorem unit_of_a_hold (h : Hold n) (o : Outs n) (r : Fin n) :
    phases (h.act o) r = unitOf (h.b r) (h.c r) * phases o (h.σ r) := by
  rw [Hold.act, phases_mono, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, P]
  congr 1
  simp [Matrix.mulVec, dotProduct]

theorem unit_is_a_power (b c : Bool) : ∃ e : ℕ, unitOf b c = Complex.I ^ e := by
  cases b <;> cases c
  · exact ⟨0, by simp [unitOf]⟩
  · exact ⟨2, by simp [unitOf]⟩
  · exact ⟨3, by simp [unitOf, pow_succ]⟩
  · exact ⟨1, by simp [unitOf]⟩

theorem star_unit_is_a_power (b c : Bool) : ∃ e : ℕ, star (unitOf b c) = Complex.I ^ e := by
  obtain ⟨e, h⟩ := unit_is_a_power b c
  exact ⟨3 * e, by rw [h, star_pow, pow_mul]; congr 1; simp [pow_succ]⟩

theorem knocks_of_one_ring (k : Fin n) (e : ℕ) :
    ract (List.replicate e (RMove.knock k)) = diagonal (Function.update (1 : Fin n → ℂ) k (Complex.I ^ e)) := by
  induction e with
  | zero => simp [ract]
  | succ e ih =>
      rw [List.replicate_succ, ract, ih, rmat, APFOccupant.RingWords.D, diagonal_mul_diagonal]
      congr 1; funext r
      by_cases h : r = k
      · subst h; simp [pow_succ, mul_comm]
      · simp [Function.update, h]

theorem ract_app (w w' : List (RMove n)) : ract (w ++ w') = ract w * ract w' := by
  induction w with
  | nil => simp [ract]
  | cons k w ih => simp [ract, ih, Matrix.mul_assoc]

/-- Any turns of the rings, each by its own number of knocks, after any exchange, are a run. -/
theorem turns_after_an_exchange_are_a_run (e : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    ∃ w : List (RMove n), ract w = diagonal (fun r => Complex.I ^ e r) * P σ := by
  have k : ∀ l : List (Fin n), l.Nodup → ract (l.flatMap fun r => List.replicate (e r) (RMove.knock r)) =
      diagonal (fun r => if r ∈ l then Complex.I ^ e r else 1) := by
    intro l
    induction l with
    | nil => intro _; simp [ract]
    | cons a l ih =>
        intro h
        obtain ⟨ha, hl⟩ := List.nodup_cons.1 h
        rw [List.flatMap_cons, ract_app, ih hl, knocks_of_one_ring, diagonal_mul_diagonal]
        congr 1; funext r
        by_cases hr : r = a
        · subst hr; simp [ha]
        · simp [Function.update, hr]
  refine ⟨((List.finRange n).flatMap fun r => List.replicate (e r) (RMove.knock r)) ++ [RMove.exch σ], ?_⟩
  rw [ract_app, k _ (List.nodup_finRange n)]
  simp [ract, rmat]

/-- Two holds, one after the other, are one hold. -/
theorem two_holds_are_one {k : ℕ} (h h' : Hold k) : ∃ H : Hold k, ∀ o, H.act o = h'.act (h.act o) := by
  refine ⟨⟨h'.σ.trans h.σ, fun r => xor (h'.b r) (h.b (h'.σ r)),
    fun r => xor (xor (h.c (h'.σ r)) (h'.c r)) (h'.b r && h.b (h'.σ r))⟩, fun o => funext fun p => ?_⟩
  obtain ⟨r, x⟩ := p
  simp only [Hold.act, mono, Equiv.trans_apply]
  cases h'.b r <;> cases h.b (h'.σ r) <;> cases h.c (h'.σ r) <;> cases h'.c r <;> cases x <;> simp

theorem a_word_that_draws_nothing_is_one_hold : ∀ {a b : ℕ} (w : Word Fr a b), drawn w = ∅ →
    ∃ H : Hold (a + 1), ∀ (x : StM m a) (y : StM m b), Executes (stepM m) w x y → HEq (m.outs b y.1) (H.act (m.outs a x.1))
  | _, _, Word.nil _, _ => ⟨⟨1, fun _ => false, fun _ => false⟩, fun x y h => by
      cases h
      refine heq_of_eq (funext fun p => ?_)
      simp [Hold.act, mono]⟩
  | _, _, Word.cons (Fr.hold h) w, hw => by
      obtain ⟨H, hH⟩ := a_word_that_draws_nothing_is_one_hold w hw
      obtain ⟨K, hK⟩ := two_holds_are_one h H
      refine ⟨K, fun x y => ?_⟩
      rintro ⟨z, ⟨hz, _⟩, e⟩
      have := hH z y e
      rw [hz] at this
      rw [hK, ← m.acts]
      exact this
  | _, _, Word.cons (Fr.draw o) w, hw => absurd hw (Finset.insert_ne_empty _ _)

theorem read_against (o : Outs (n + 1)) (r : Fin n) : phases (readAgainst o) r = phases o r.succ * star (phases o 0) :=
  (read_against_one_more_ring_the_common_knock_changes_nothing o).2.1 r

theorem runs_of_a_family (w : List (RMove n)) (P : List (Outs n)) :
    famNum (P.map (doneTo (holdsOf w))) = ract w *ᵥ famNum P := by
  induction P with
  | nil => simp [famNum]
  | cons p P ih =>
      have a : ∀ (p : Outs n) (P : List (Outs n)), famNum (p :: P) = phases p + famNum P := fun _ _ => rfl
      rw [List.map_cons, a, a, ih, a_run_does_what_its_matrix_does, Matrix.mulVec_add]

/-- **A closed process respects merging exactly when it leaves the reference in its place, and then it is a run.**
With two rings read or more, a hold of the context's rings carries families that read alike to families that read alike
exactly when ring 0 stays at ring 0; and exactly then it does to every reading what a run of the rings read does. -/
theorem merging_is_respected_exactly_when_the_reference_stays (hn : 2 ≤ n) (H : Hold (n + 1)) :
    (RespectsMerging H ↔ H.σ 0 = 0) ∧
      (H.σ 0 = 0 ↔ ∃ w : List (RMove n), ∀ o, readAgainst (H.act o) = doneTo (holdsOf w) (readAgainst o)) := by
  have run : H.σ 0 = 0 → ∃ w : List (RMove n), ∀ o, readAgainst (H.act o) = doneTo (holdsOf w) (readAgainst o) := by
    intro h0
    obtain ⟨⟨p, σ⟩, hσ⟩ := Equiv.Perm.decomposeFin.symm.surjective H.σ
    have hp : p = 0 := by rw [← hσ, Equiv.Perm.decomposeFin_symm_apply_zero] at h0; exact h0
    have hs : ∀ r : Fin n, H.σ r.succ = (σ r).succ := fun r => by
      rw [← hσ, Equiv.Perm.decomposeFin_symm_apply_succ, hp]; simp
    choose e he using fun r : Fin n => unit_is_a_power (H.b r.succ) (H.c r.succ)
    obtain ⟨e0, he0⟩ := star_unit_is_a_power (H.b 0) (H.c 0)
    obtain ⟨w, hw⟩ := turns_after_an_exchange_are_a_run (fun r => e r + e0) σ
    refine ⟨w, fun o => phases_tell_all (funext fun r => ?_)⟩
    rw [a_run_does_what_its_matrix_does, hw, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, read_against,
      unit_of_a_hold, unit_of_a_hold, h0, hs, star_mul', he, he0]
    have : (P σ *ᵥ phases (readAgainst o)) r = phases (readAgainst o) (σ r) := by simp [P, Matrix.mulVec, dotProduct]
    rw [this, read_against, pow_add]; ring
  have resp : (∃ w : List (RMove n), ∀ o, readAgainst (H.act o) = doneTo (holdsOf w) (readAgainst o)) → RespectsMerging H := by
    rintro ⟨w, hw⟩ P P' h
    have a : ∀ P : List (Outs (n + 1)), (P.map fun o => readAgainst (H.act o)) = (P.map readAgainst).map (doneTo (holdsOf w)) :=
      fun P => by simp [hw]
    rw [a, a, same_counts_iff_same_number, runs_of_a_family, runs_of_a_family, (same_counts_iff_same_number _ _).1 h]
  have stay : RespectsMerging H → H.σ 0 = 0 := by
    intro h
    by_contra h0
    obtain ⟨r, hr⟩ : ∃ r : Fin n, H.σ r.succ ≠ 0 := by
      by_contra hall
      push Not at hall
      have := H.σ.injective ((hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm)
      simp [Fin.ext_iff] at this
    let u : Outs (n + 1) := fun _ => false
    let v : Outs (n + 1) := fun p => decide (p.1 ≠ 0)
    have before : ∀ i, oriented ([u, v].map readAgainst) i = oriented (([] : List (Outs (n + 1))).map readAgainst) i := by
      intro i; obtain ⟨s, b⟩ := i
      cases b <;> simp [oriented, u, v, readAgainst, against]
    have after := h [u, v] [] before (r, false)
    have same : readAgainst (H.act v) (r, false) = readAgainst (H.act u) (r, false) := by
      have e : ∀ s b, H.σ s ≠ 0 → H.act v (s, b) = !(H.act u (s, b)) := fun s b hs => by
        simp [Hold.act, mono, u, v, hs]
      simp only [readAgainst, e _ _ h0, e _ _ hr]
      cases H.act u (0, false) <;> cases H.act u (0, true) <;> cases H.act u (r.succ, false) <;>
        cases H.act u (r.succ, true) <;> simp [against]
    simp only [List.map_cons, List.map_nil, oriented, List.sum_cons, List.sum_nil, same] at after
    split_ifs at after <;> omega
  exact ⟨⟨stay, fun h => resp (run h)⟩, run, fun h => stay (resp h)⟩

/-- **2b. The closed experiments of merged families.** A process that keeps no record does one hold to the context's
rings. Families that read alike still read alike after it exactly when it leaves the reference in its place, and then it
does to every reading what a run does. So the runs are all of them. -/
theorem the_closed_processes_of_merged_families_are_the_runs (hn : 2 ≤ n) (W : Word Fr n n) (hW : resource n ⟨n, W⟩ = ∅) :
    ∃ H : Hold (n + 1), (∀ x y : StM m n, Executes (stepM m) W x y → m.outs n y.1 = H.act (m.outs n x.1)) ∧
      (RespectsMerging H ↔ ∃ w : List (RMove n), ∀ x y : StM m n, Executes (stepM m) W x y →
        readAgainst (m.outs n y.1) = doneTo (holdsOf w) (readAgainst (m.outs n x.1))) := by
  have d : drawn W = ∅ := by unfold resource at hW; rwa [kept_is_drawn, Finset.image_eq_empty] at hW
  obtain ⟨H, hH⟩ := a_word_that_draws_nothing_is_one_hold m W d
  have hH' : ∀ x y : StM m n, Executes (stepM m) W x y → m.outs n y.1 = H.act (m.outs n x.1) :=
    fun x y e => eq_of_heq (hH x y e)
  obtain ⟨h1, h2⟩ := merging_is_respected_exactly_when_the_reference_stays hn H
  refine ⟨H, hH', (h1.trans h2).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩; exact ⟨w, fun x y e => by rw [hH' x y e, hw]⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun o => ?_⟩
    obtain ⟨x, hx⟩ := m.every n o
    obtain ⟨y, e, _⟩ := a_word_that_draws_nothing_runs m W d (x, ∅) rfl
    have := hw _ _ e
    rw [hH' _ _ e, hx] at this
    exact this

theorem runNum_append (S S' : List (List (RMove n))) : runNum (S ++ S') = runNum S + runNum S' := by simp [runNum]

theorem famNum_cons (p : Outs n) (P : List (Outs n)) : famNum (p :: P) = phases p + famNum P := rfl

theorem twoEnded_add_in (x x' y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    twoEnded (x + x') y M = twoEnded x y M + twoEnded x' y M := by
  simp [twoEnded, mulVec_add, dotProduct_add]

theorem twoEnded_add_out (x y y' : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    twoEnded x (y + y') M = twoEnded x y M + twoEnded x y' M := by
  simp [twoEnded, star_add, add_dotProduct]

theorem twoEnded_zero_in (y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : twoEnded 0 y M = 0 := by simp [twoEnded]

theorem twoEnded_zero_out (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : twoEnded x 0 M = 0 := by simp [twoEnded]

theorem one_end (eps : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e) (e : Outs n) (w : List (RMove n))
    (p : Outs n) : familyReading eps [doneTo (holdsOf w ++ T e) p] = eps * twoEnded (phases p) (phases e) (ract w) := by
  rw [of_one_it_is_the_bill_less_half_the_whole, doneTo_append, what_reads_marked_at_the_end _ _ _ (hT e)]
  have h := the_score_counts_what_is_read_alike e (doneTo (holdsOf w) p)
  rw [a_run_does_what_its_matrix_does] at h
  have t : score (phases e) (ract w *ᵥ phases p) = twoEnded (phases p) (phases e) (ract w) := by
    rw [score_eq]; simp [twoEnded, dotProduct, Complex.re_sum]
  rw [← t, h]; ring

/-- **3. It is `eps` times the two-ended score of the families' numbers.** -/
theorem runScore_eq (eps : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e) (E : List (Outs n))
    (S : List (List (RMove n))) (P : List (Outs n)) :
    runScore eps T E S P = eps * twoEnded (famNum P) (famNum E) (runNum S) := by
  have z : familyReading eps ([] : List (Outs n)) = 0 := by simp [familyReading, oriented]
  have a : ∀ e w, familyReading eps (P.map fun p => doneTo (holdsOf w ++ T e) p) =
      eps * twoEnded (famNum P) (phases e) (ract w) := by
    intro e w
    induction P with
    | nil => simp [z, famNum, twoEnded_zero_in]
    | cons p P ih =>
        rw [List.map_cons, ← List.singleton_append, families_side_by_side_add, ih, one_end eps T hT, famNum_cons,
          twoEnded_add_in]; ring
  have b : ∀ e, familyReading eps (S.flatMap fun w => P.map fun p => doneTo (holdsOf w ++ T e) p) =
      eps * twoEnded (famNum P) (phases e) (runNum S) := by
    intro e
    induction S with
    | nil => simp [z, runNum]
    | cons w S ih =>
        rw [List.flatMap_cons, families_side_by_side_add, a, ih, show runNum (w :: S) = ract w + runNum S from rfl,
          map_add]; ring
  unfold runScore endsOf
  induction E with
  | nil => simp [z, famNum, twoEnded_zero_out]
  | cons e E ih => rw [List.flatMap_cons, families_side_by_side_add, b, ih, famNum_cons, twoEnded_add_out]; ring

/-- 4. Doing nothing between them, it is K1's merged score. -/
theorem doing_nothing_it_is_K1s_score (eps : ℝ) (T : Outs n → List (Hold n)) (E P : List (Outs n)) :
    runScore eps T E [[]] P = mergedOn id eps T E P := by
  simp [runScore, endsOf, mergedOn, ends, holdsOf]

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
/-- **5. Each closed experiment is one completed run of the occupant's own context.** Prepare `x`, do the run `w`, run
any test of `e`, and draw what then reads marked. The run is there from every preparation, inside the capacity; it
keeps no record until it draws; and its bill, less half of the whole bill, is the score. -/
theorem each_closed_experiment_is_one_run (T : Outs n → List (Hold n)) (_hT : ∀ e, Tests (T e) e) (e : Outs n)
    (w : List (RMove n)) (x : StM m n) (hx : x.2 = ∅) :
    let l := holdsOf w ++ T e
    let S := marked (doneTo l (readAgainst (m.outs n x.1)))
    (∃ z y : StM m n, z.2 = ∅ ∧ Executes (stepM m) (after l (Word.nil n)) x z ∧ Executes (stepM m) (testWord l S) x y ∧ y.2 = S) ∧
    CtM m eps C n x ⟨n, testWord l S⟩ ∧
    runScore (eps : ℝ) T [e] [w] [readAgainst (m.outs n x.1)] =
      (calibration eps n (resource n ⟨n, testWord l S⟩) : ℝ) - (calibration eps n (resource n (whole n).val) : ℝ) / 2 := by
  intro l S
  obtain ⟨⟨z, y, h1, h2, h3, h4, _⟩, h5, h6⟩ := the_completed_run m eps C hC l x hx
  refine ⟨⟨z, y, h1, h2, h3, h4⟩, h5, ?_⟩
  rw [h6, the_whole_reading_costs_two_epsilon_a_ring]
  show familyReading (eps : ℝ) (endsOf T [e] [w] [readAgainst (m.outs n x.1)]) = _
  rw [show endsOf T [e] [w] [readAgainst (m.outs n x.1)] = [doneTo l (readAgainst (m.outs n x.1))] by simp [endsOf, l],
    of_one_it_is_the_bill_less_half_the_whole]
  push_cast; ring

end APFSib.K2OnTheOccupant
