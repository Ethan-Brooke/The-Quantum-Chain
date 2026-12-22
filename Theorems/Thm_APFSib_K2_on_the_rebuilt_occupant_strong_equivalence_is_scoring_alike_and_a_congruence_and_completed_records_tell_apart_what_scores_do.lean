/-
name: APFSib_K2_on_the_rebuilt_occupant_strong_equivalence_is_scoring_alike_and_a_congruence_and_completed_records_tell_apart_what_scores_do
title: K2 on the rebuilt occupant: strong equivalence is scoring alike and a congruence, and completed records tell apart just what scores do
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Every Gaussian number, doubled, is a family's, and every Gaussian map, doubled, is a family of runs'.
 2. Two families of runs are strongly equivalent exactly when they score alike with nothing before or after; and strong equivalence is kept by
    every closed prefix and suffix, and by drawing families side by side.
 3. Two runs score alike exactly when every process of the context that can follow one can follow the other. Two families of runs score alike
    exactly when their ends always have the same joint counts.
 4. On formal sums: a formal sum of runs is a sum of runs; the score of a family is the family's; and a formal sum scores as nought exactly when
    its map is nought.
note: Sib: research, not reviewed. Only the rebuilt occupant. One bound variable is renamed Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_StrongEquivalenceOfFamiliesOfRunsFormalSumsOfRunsAndTheTwoNullSpaces
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_which_closed_experiments_count_and_the_score_of_a_family_of_them_is_its_bill_less_half_of_the_whole
import Definitions.Def_APFSib_ARunAsHoldsWhatRespectsMergingAndTheScoreOfAFamilyOfTestsRunsAndPreparations

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

theorem famNum_append (P P' : List (Outs n)) : famNum (P ++ P') = famNum P + famNum P' := by simp [famNum]

theorem the_reverse_reads_minus (o : Outs n) : phases (fun i => !o i) = -phases o := by
  funext r; unfold phases
  cases h0 : o (r, false) <;> cases h1 : o (r, true) <;> simp [ph, h0, h1]

/-- Families of preparations have every number whose entries are twice Gaussian whole numbers. -/
theorem every_doubled_number_is_a_familys (x : Fin n → GaussianInt) :
    ∃ P : List (Outs n), famNum P = fun r => 2 * (x r).toComplex := by
  let G : AddSubgroup (Fin n → ℂ) :=
    { carrier := {v | ∃ P : List (Outs n), famNum P = v}
      add_mem' := by rintro _ _ ⟨P, rfl⟩ ⟨P', rfl⟩; exact ⟨P ++ P', famNum_append P P'⟩
      zero_mem' := ⟨[], by simp [famNum]⟩
      neg_mem' := by
        rintro _ ⟨P, rfl⟩
        refine ⟨P.map fun o i => !o i, ?_⟩
        induction P with
        | nil => simp [famNum]
        | cons p P ih => rw [List.map_cons, famNum_cons, ih, famNum_cons, the_reverse_reads_minus, neg_add] }
  have one : ∀ o : Outs n, phases o ∈ G := fun o => ⟨[o], by simp [famNum]⟩
  have a : ∀ k : Fin n, (Pi.single k 2 : Fin n → ℂ) ∈ G := by
    intro k
    have := G.sub_mem (one fun _ => false) (one fun p => decide (p.1 = k))
    convert this using 1
    funext r; by_cases h : r = k
    · subst h; simp [phases, ph]; norm_num
    · simp [phases, ph, h]
  have b : ∀ k : Fin n, (Pi.single k (2 * Complex.I) : Fin n → ℂ) ∈ G := by
    intro k
    have := G.sub_mem (one fun p => decide (p.1 = k) && !p.2) (one fun p => decide (p.1 = k) && p.2)
    convert this using 1
    funext r; by_cases h : r = k
    · subst h; simp [phases, ph]; ring
    · simp [phases, ph, h]
  have all : (fun r => 2 * (x r).toComplex) = ∑ k, ((x k).re • (Pi.single k 2 : Fin n → ℂ) + (x k).im • Pi.single k (2 * Complex.I)) := by
    funext r
    rw [Finset.sum_apply, Finset.sum_eq_single r]
    · simp [GaussianInt.toComplex_def]; ring
    · intro k _ h; simp [Ne.symm h]
    · simp
  show (fun r => 2 * (x r).toComplex) ∈ G
  rw [all]
  exact G.sum_mem fun k _ => G.add_mem (G.zsmul_mem (a k) _) (G.zsmul_mem (b k) _)

/-- Turning every ring right round is a run: a run beside it leaves nothing. -/
theorem the_turn_right_round_is_a_run : ∃ w : List (RMove n), ract w = -1 := by
  obtain ⟨w, hw⟩ := turns_after_an_exchange_are_a_run (fun _ : Fin n => 2) 1
  refine ⟨w, ?_⟩
  rw [hw, P_one', Matrix.mul_one]
  ext a b; by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- **1. Families of runs have every map of Gaussian whole numbers, doubled.** -/
theorem every_doubled_map_is_a_familys (M : Matrix (Fin n) (Fin n) GaussianInt) :
    ∃ S : List (List (RMove n)), runNum S = (2 : ℤ) • M.map GaussianInt.toComplex := by
  obtain ⟨t, ht⟩ := the_turn_right_round_is_a_run (n := n)
  have neg : ∀ S : List (List (RMove n)), ∃ S', runNum S' = -runNum S := by
    intro S
    refine ⟨S.map (t ++ ·), ?_⟩
    induction S with
    | nil => simp [runNum]
    | cons w S ih =>
        have c : ∀ (w : List (RMove n)) S, runNum (w :: S) = ract w + runNum S := fun _ _ => rfl
        rw [List.map_cons, c, c, ih, ract_app, ht, neg_add]; simp
  have key : ∀ X ∈ Submodule.span ℤ (Set.range (ractZ (n := n))), ∃ S, runNum S = X.map GaussianInt.toComplex := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X h => obtain ⟨w, rfl⟩ := h; exact ⟨[w], by simp [runNum, ractZ_map]⟩
    | zero => exact ⟨[], by ext; simp [runNum]⟩
    | add X Y _ _ hX hY =>
        obtain ⟨S, hS⟩ := hX; obtain ⟨S', hS'⟩ := hY
        exact ⟨S ++ S', by rw [runNum_append, hS, hS']; ext; simp⟩
    | smul k X _ h =>
        obtain ⟨S, hS⟩ := h
        have nat : ∀ (j : ℕ) (S : List (List (RMove n))), ∃ S', runNum S' = (j : ℤ) • runNum S := by
          intro j S
          induction j with
          | zero => exact ⟨[], by simp [runNum]⟩
          | succ j ih => obtain ⟨S', h⟩ := ih; exact ⟨S' ++ S, by rw [runNum_append, h]; push_cast; rw [add_smul, one_smul]⟩
        have e : (k • X).map GaussianInt.toComplex = k • X.map GaussianInt.toComplex := by
          ext i j; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_zsmul]
        rw [e, ← hS]
        obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
        · exact nat j S
        · obtain ⟨S1, h1⟩ := nat j S; obtain ⟨S2, h2⟩ := neg S1
          exact ⟨S2, by rw [h2, h1, neg_smul]⟩
  obtain ⟨S, hS⟩ := key _ (twice_every_map_is_a_whole_combination_of_runs M)
  exact ⟨S, by rw [hS]; ext i j; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_zsmul]⟩

theorem runNum_through (V S Un : List (List (RMove n))) : runNum (through V S Un) = runNum V * runNum S * runNum Un := by
  have c : ∀ (w : List (RMove n)) S, runNum (w :: S) = ract w + runNum S := fun _ _ => rfl
  have a : ∀ v w, runNum (Un.map fun u => v ++ w ++ u) = ract v * ract w * runNum Un := by
    intro v w
    induction Un with
    | nil => simp [runNum]
    | cons u Un ih => rw [List.map_cons, c, ih, c, ract_app, ract_app, mul_add]
  have b : ∀ v, runNum (S.flatMap fun w => Un.map fun u => v ++ w ++ u) = ract v * runNum S * runNum Un := by
    intro v
    induction S with
    | nil => simp [runNum]
    | cons w S ih => rw [List.flatMap_cons, runNum_append, a, ih, c, mul_add, add_mul]
  unfold through
  induction V with
  | nil => simp [runNum]
  | cons v V ih => rw [List.flatMap_cons, runNum_append, b, ih, c, add_mul, add_mul]

theorem the_scores_tell_maps_apart (M M' : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ e p : Outs n, twoEnded (phases p) (phases e) M = twoEnded (phases p) (phases e) M') : M = M' := by
  have fam : ∀ E P : List (Outs n), twoEnded (famNum P) (famNum E) (M - M') = 0 := by
    intro E P
    have one : ∀ e, twoEnded (famNum P) (phases e) (M - M') = 0 := by
      intro e
      induction P with
      | nil => simp [famNum, twoEnded_zero_in]
      | cons p P ih => rw [famNum_cons, twoEnded_add_in, ih, map_sub, h, sub_self, add_zero]
    induction E with
    | nil => simp [famNum, twoEnded_zero_out]
    | cons e E ih => rw [famNum_cons, twoEnded_add_out, ih, one, add_zero]
  rw [← sub_eq_zero]
  have ent : ∀ (i j : Fin n) (u : GaussianInt), (star u.toComplex * (M - M') i j).re = 0 := by
    intro i j u
    obtain ⟨P, hP⟩ := every_doubled_number_is_a_familys (Pi.single j (1 : GaussianInt))
    obtain ⟨E, hE⟩ := every_doubled_number_is_a_familys (Pi.single i u)
    have := fam E P
    have hP' : famNum P = Pi.single j 2 := by
      rw [hP]; funext r; by_cases hr : r = j
      · subst hr; simp
      · simp [hr]
    have hE' : famNum E = Pi.single i (2 * u.toComplex) := by
      rw [hE]; funext r; by_cases hr : r = i
      · subst hr; simp
      · simp [hr]
    rw [hP', hE'] at this
    have e : twoEnded (Pi.single j 2) (Pi.single i (2 * u.toComplex)) (M - M') = 4 * (star u.toComplex * (M - M') i j).re := by
      have s : star (Pi.single i (2 * u.toComplex) : Fin n → ℂ) = Pi.single i (star (2 * u.toComplex)) := by
        funext r; by_cases hr : r = i
        · subst hr; simp
        · simp [hr]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [s, single_dotProduct]
      have : ((M - M') *ᵥ (Pi.single j 2 : Fin n → ℂ)) i = (M - M') i j * 2 := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [this, star_mul', star_ofNat, show (2 : ℂ) * star u.toComplex * ((M - M') i j * 2) =
        ((4 : ℝ) : ℂ) * (star u.toComplex * (M - M') i j) by push_cast; ring, Complex.re_ofReal_mul]
    rw [e] at this; linarith
  ext i j
  apply Complex.ext
  · simpa using ent i j 1
  · have := ent i j ⟨0, 1⟩
    simpa [GaussianInt.toComplex_def'] using this

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

include heps hT in
/-- **2. Two families of closed runs are strongly equivalent exactly when single tests on single preparations score them
alike,** and exactly when their numbers are the same. -/
theorem strongly_equivalent_exactly_when_scored_alike (S S' : List (List (RMove n))) :
    (StrongEq eps T S S' ↔ ∀ e p, runScore eps T [e] S [p] = runScore eps T [e] S' [p]) ∧
      (StrongEq eps T S S' ↔ runNum S = runNum S') := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  have back : (∀ e p, runScore eps T [e] S [p] = runScore eps T [e] S' [p]) → runNum S = runNum S' := by
    intro h
    refine the_scores_tell_maps_apart _ _ fun e p => ?_
    have := h e p
    rw [runScore_eq eps T hT, runScore_eq eps T hT, one, one] at this
    exact mul_left_cancel₀ heps.ne' this
  have on : runNum S = runNum S' → StrongEq eps T S S' := by
    intro h V Un E P
    rw [runScore_eq eps T hT, runScore_eq eps T hT, runNum_through, runNum_through, h]
  have down : StrongEq eps T S S' → ∀ e p, runScore eps T [e] S [p] = runScore eps T [e] S' [p] := by
    intro h e p
    have := h [[]] [[]] [e] [p]
    simpa [through] using this
  exact ⟨⟨down, fun h => on (back h)⟩, fun h => back (down h), on⟩

include heps hT in
/-- **3. It is a strong congruence:** kept by any closed prefix and suffix, and by drawing families side by side. -/
theorem strong_equivalence_is_a_congruence (S S' : List (List (RMove n))) (h : StrongEq eps T S S') :
    (∀ V Un, StrongEq eps T (through V S Un) (through V S' Un)) ∧
      ∀ R R', StrongEq eps T R R' → StrongEq eps T (S ++ R) (S' ++ R') := by
  have k := fun A B => (strongly_equivalent_exactly_when_scored_alike eps heps T hT A B).2
  refine ⟨fun V Un => (k _ _).2 ?_, fun R R' hR => (k _ _).2 ?_⟩
  · rw [runNum_through, runNum_through, (k _ _).1 h]
  · rw [runNum_append, runNum_append, (k _ _).1 h, (k _ _).1 hR]

theorem holds_read_alike (h : Hold (n + 1)) (o o' : Outs (n + 1)) (e : readAgainst o = readAgainst o') :
    readAgainst (h.act o) = readAgainst (h.act o') := by
  have rel : ∀ s : Fin (n + 1), phases o s * star (phases o 0) = phases o' s * star (phases o' 0) := by
    have u : ∀ o : Outs (n + 1), phases o 0 * star (phases o 0) = 1 := fun o => by
      unfold phases; cases o (0, false) <;> cases o (0, true) <;> simp [ph]
    refine Fin.cases ?_ fun r => ?_
    · rw [u, u]
    · rw [← read_against, ← read_against, e]
  refine phases_tell_all (funext fun r => ?_)
  rw [read_against, read_against]
  simp only [unit_of_a_hold]
  have u : ∀ o : Outs (n + 1), star (phases o 0) * phases o 0 = 1 := fun o => by
    unfold phases; cases o (0, false) <;> cases o (0, true) <;> simp [ph]
  have split : ∀ (o : Outs (n + 1)) (i j : Fin (n + 1)), phases o i * star (phases o j) =
      (phases o i * star (phases o 0)) * star (phases o j * star (phases o 0)) := by
    intro o i j
    rw [star_mul', star_star]
    calc phases o i * star (phases o j) = phases o i * (star (phases o 0) * phases o 0) * star (phases o j) := by rw [u, mul_one]
      _ = _ := by ring
  have := split o (h.σ r.succ) (h.σ 0)
  rw [rel, rel, ← split o'] at this
  rw [star_mul', star_mul']
  linear_combination (unitOf (h.b r.succ) (h.c r.succ) * star (unitOf (h.b 0) (h.c 0))) * this

variable (m : Made)

/-- What can follow a state hangs on what it reads and on the records kept, and on nothing else. -/
theorem what_reads_alike_is_followed_alike : ∀ {a b : ℕ} (v : Word Fr a b) (x x' : StM m a),
    readAgainst (m.outs a x.1) = readAgainst (m.outs a x'.1) → x.2 = x'.2 →
      (∃ y, Executes (stepM m) v x y) → ∃ y, Executes (stepM m) v x' y
  | _, _, Word.nil _, _, x', _, _, _ => ⟨x', rfl⟩
  | _, _, Word.cons (Fr.hold h) v, x, x', e, k, he => by
      obtain ⟨y, z, ⟨hz, hk⟩, r⟩ := he
      have e' : readAgainst (m.outs _ (m.act _ h x.1)) = readAgainst (m.outs _ (m.act _ h x'.1)) := by
        rw [m.acts, m.acts]; exact holds_read_alike h _ _ e
      obtain ⟨y', r'⟩ := what_reads_alike_is_followed_alike v z (m.act _ h x'.1, x'.2) (by rw [hz]; exact e')
        (by rw [hz]; exact k) ⟨y, r⟩
      refine ⟨y', _, ⟨rfl, fun o ho => ?_⟩, r'⟩
      have := hk o (by rw [k]; exact ho)
      rw [hz] at this
      show readAgainst (m.outs _ (m.act _ h x'.1)) o = _
      rw [← e', ← e]; exact this
  | _, _, Word.cons (Fr.draw o) v, x, x', e, k, he => by
      obtain ⟨y, z, ⟨hz, ht⟩, r⟩ := he
      obtain ⟨y', r'⟩ := what_reads_alike_is_followed_alike v z (x'.1, insert o x'.2) (by rw [hz]; exact e)
        (by rw [hz]; show insert o x.2 = _; rw [k]) ⟨y, r⟩
      exact ⟨y', _, ⟨rfl, by rw [← e]; exact ht⟩, r'⟩

theorem what_runs_after_holds (l : List (Hold n)) (v : Word Fr n n) (x : StM m n) (hx : x.2 = ∅) :
    (∃ y, Executes (stepM m) (after l v) x y) ↔ ∃ z : StM m n, z.2 = ∅ ∧
      readAgainst (m.outs n z.1) = doneTo l (readAgainst (m.outs n x.1)) ∧ ∃ y, Executes (stepM m) v z y := by
  constructor
  · intro h
    induction l generalizing x with
    | nil => exact ⟨x, hx, rfl, h⟩
    | cons a l ih =>
        obtain ⟨y, z, ⟨hz, _⟩, r⟩ := h
        obtain ⟨z', h1, h2, h3⟩ := ih z (by rw [hz]; exact hx) ⟨y, r⟩
        refine ⟨z', h1, ?_, h3⟩
        rw [h2, hz]
        show doneTo l (readAgainst (m.outs n (m.act n (lift a) x.1))) = doneTo l (a.act (readAgainst (m.outs n x.1)))
        rw [m.acts, a_lifted_hold_acts_on_the_readings]
  · rintro ⟨z, h1, h2, y, r⟩
    obtain ⟨z', h1', h2', h3'⟩ := holds_run m l x hx
    obtain ⟨y', r'⟩ := what_reads_alike_is_followed_alike m v z z' (by rw [h2, h2']) (by rw [h1, h1']) ⟨y, r⟩
    exact ⟨y', h3' v y' r'⟩

include heps hT in
/-- **4. Completed-record totality.** Two closed runs score alike in every completed experiment exactly when, from every
preparation, every process of the context that can follow the one can follow the other, whatever holds it does and
whatever records it draws. The records that such a process keeps, and its bill, are its own drawings either way. So every
difference that a record can show is shown by a completed score. -/
theorem completed_record_totality (w w' : List (RMove n)) :
    (∀ e p, runScore eps T [e] [w] [p] = runScore eps T [e] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes (stepM m) (after (holdsOf w) v) x y) ↔ ∃ y, Executes (stepM m) (after (holdsOf w') v) x y) := by
  have k := strongly_equivalent_exactly_when_scored_alike eps heps T hT [w] [w']
  have num : ∀ w : List (RMove n), runNum [w] = ract w := fun w => by simp [runNum]
  rw [← k.1, k.2, num, num]
  constructor
  · intro h v x hx
    rw [what_runs_after_holds m _ _ _ hx, what_runs_after_holds m _ _ _ hx]
    have : ∀ o, doneTo (holdsOf w) o = doneTo (holdsOf w') o := fun o => phases_tell_all (by
      rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, h])
    rw [this]
  · intro h
    refine the_scores_tell_maps_apart _ _ fun e p => ?_
    have same : ∀ o, doneTo (holdsOf w) o = doneTo (holdsOf w') o := by
      have half : ∀ a b : List (RMove n), (∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
          (∃ y, Executes (stepM m) (after (holdsOf a) v) x y) → ∃ y, Executes (stepM m) (after (holdsOf b) v) x y) →
          ∀ o i, doneTo (holdsOf a) o i = true → doneTo (holdsOf b) o i = true := by
        intro a b hab o i hi
        obtain ⟨x, hx⟩ := m.every n (place o)
        have rx : readAgainst (m.outs n x) = o := by rw [hx, every_combination_is_held]
        obtain ⟨z, h1, h2, _⟩ := holds_run m (holdsOf a) (x, ∅) rfl
        have := hab (Word.cons (Fr.draw i) (Word.nil n)) (x, ∅) rfl ((what_runs_after_holds m _ _ _ rfl).2
          ⟨z, h1, h2, _, _, ⟨rfl, by rw [h2]; show doneTo _ (readAgainst (m.outs n x)) i = true; rw [rx]; exact hi⟩, rfl⟩)
        obtain ⟨z', _, h2', y, u, ⟨_, ht⟩, _⟩ := (what_runs_after_holds m _ _ _ rfl).1 this
        rw [h2'] at ht
        rwa [← rx]
      intro o; funext i
      have a := half w w' (fun v x hx => (h v x hx).1) o i
      have b := half w' w (fun v x hx => (h v x hx).2) o i
      cases h1 : doneTo (holdsOf w) o i <;> cases h2 : doneTo (holdsOf w') o i <;> simp_all
    have := a_run_does_what_its_matrix_does w p
    rw [same, a_run_does_what_its_matrix_does] at this
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, this]

theorem endsAfter_num (S : List (List (RMove n))) (P : List (Outs n)) : famNum (endsAfter S P) = runNum S *ᵥ famNum P := by
  induction S with
  | nil => simp [endsAfter, famNum, runNum]
  | cons w S ih =>
      rw [endsAfter, List.flatMap_cons, famNum_append, runs_of_a_family, ← endsAfter, ih,
        show runNum (w :: S) = ract w + runNum S from rfl, Matrix.add_mulVec]

include heps hT in
/-- **5. Totality for families.** Two families of closed runs score alike exactly when, on every family of preparations,
their ends have the same oriented multiplicities: all that a record of a family that keeps no record of its members reads. -/
theorem completed_record_totality_of_families (S S' : List (List (RMove n))) :
    (∀ e p, runScore eps T [e] S [p] = runScore eps T [e] S' [p]) ↔
      ∀ P i, oriented (endsAfter S P) i = oriented (endsAfter S' P) i := by
  have k := strongly_equivalent_exactly_when_scored_alike eps heps T hT S S'
  rw [← k.1, k.2]
  constructor
  · intro h P; rw [same_counts_iff_same_number, endsAfter_num, endsAfter_num, h]
  · intro h
    refine the_scores_tell_maps_apart _ _ fun e p => ?_
    have := (same_counts_iff_same_number _ _).1 (h [p])
    rw [endsAfter_num, endsAfter_num, show famNum [p] = phases p by simp [famNum]] at this
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, this]

theorem mat_run (w : List (RMove n)) : mat n (run w) = ract w := by
  rw [mat, run, MonoidAlgebra.lift_of]; rfl

theorem mat_fam (S : List (List (RMove n))) : mat n (fam S) = runNum S := by
  induction S with
  | nil => simp [fam, runNum]
  | cons w S ih => rw [show fam (w :: S) = run w + fam S from rfl, map_add, mat_run, ih]; rfl

theorem fam_append (S S' : List (List (RMove n))) : fam (S ++ S') = fam S + fam S' := by simp [fam]

include hT in
/-- On a family it is the family's completed score. -/
theorem formalScore_of_a_family (e p : Outs n) (S : List (List (RMove n))) :
    formalScore eps e p (fam S) = runScore eps T [e] S [p] := by
  rw [runScore_eq eps T hT]
  simp [formalScore, mat_fam, famNum]

theorem every_formal_sum_is_of_runs (X : Formal n) : X ∈ Submodule.span ℝ (Set.range (run (n := n))) := by
  induction X using MonoidAlgebra.induction_on with
  | of w => exact Submodule.subset_span ⟨w.toList, rfl⟩
  | add X Y hX hY => exact Submodule.add_mem _ hX hY
  | smul r X hX => exact Submodule.smul_mem _ _ hX

include heps in
theorem nullScore_iff (X : Formal n) : X ∈ nullScore eps ↔ mat n X = 0 := by
  simp only [nullScore, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h
    refine the_scores_tell_maps_apart _ _ fun e p => ?_
    have := h e p
    simp only [formalScore, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_left heps.ne'
  · intro h e p; simp [formalScore, h]

end APFSib.K2OnTheOccupant
