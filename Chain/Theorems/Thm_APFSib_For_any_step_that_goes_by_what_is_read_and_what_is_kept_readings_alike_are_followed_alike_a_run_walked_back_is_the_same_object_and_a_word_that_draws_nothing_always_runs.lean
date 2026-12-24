/-
name: APFSib_For_any_step_that_goes_by_what_is_read_and_what_is_kept_readings_alike_are_followed_alike_a_run_walked_back_is_the_same_object_and_a_word_that_draws_nothing_always_runs
title: For any step that goes by what is read and what is kept, readings alike are followed alike, a run walked back is the same object, and a word that draws nothing always runs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the kept record tested (Closet sib/Research/The_kept_record_tested_2026-12-23), 23 December 2026, 19:20. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_trees_does, followed_alike, one_object, rings_after_read, walked_back_for_any_step, followed_alike_exactly_when_they_do_alike, no_drawing_same_rings, no_drawing_runs, some_preparation_stops_it, nothing_drawn, no_drawing_always_runs, a_common_knock_is_not_read, nor_any_number_of_them.
note: The sentence on a kept record stays in the count (BASIS 74). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AStepThatGoesByWhatIsReadAndWhatIsKept
import Theorems.Thm_APFSib_The_closing_theorem_and_K4_and_K5_hold_for_any_step_of_the_rebuilt_occupant_that_does_the_plain_things_K4_with_what_is_drawn_staying_while_other_marks_are_drawn

set_option autoImplicit false

namespace APFSib.AnyStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant

variable {M : Made}

theorem the_trees_does (M : Made) : GoesByWhatIsRead (theTrees M) := by
  intro g h f x x' y hr hk r
  cases f with
  | hold a =>
    obtain ⟨r1, r2⟩ := r
    have e' : readAgainst (M.outs _ (M.act _ a x.1)) = readAgainst (M.outs _ (M.act _ a x'.1)) := by
      rw [M.acts, M.acts]; exact holds_read_alike a _ _ hr
    refine ⟨(M.act _ a x'.1, x'.2), ⟨rfl, fun o ho => ?_⟩, by rw [r1]; exact e', by rw [r1]; exact hk⟩
    have := r2 o (hk ▸ ho)
    rw [r1] at this
    show readAgainst (M.outs _ (M.act _ a x'.1)) o = _
    rw [← e', ← hr]; exact this
  | draw o =>
    obtain ⟨r1, r2⟩ := r
    exact ⟨(x'.1, insert o x'.2), ⟨rfl, by rw [← hr]; exact r2⟩, by rw [r1]; exact hr, by rw [r1, ← hk]⟩

theorem followed_alike (s : Steps M) (hs : GoesByWhatIsRead s) {g h : ℕ} (w : Word Fr g h) (x x' : StM M g)
    (hr : readAgainst (M.outs g x.1) = readAgainst (M.outs g x'.1)) (hk : x.2 = x'.2) :
    (∃ y, Executes s.R w x y) ↔ ∃ y, Executes s.R w x' y := by
  have one : ∀ {g h : ℕ} (w : Word Fr g h) (x x' : StM M g), readAgainst (M.outs g x.1) = readAgainst (M.outs g x'.1) → x.2 = x'.2 →
      (∃ y, Executes s.R w x y) → ∃ y, Executes s.R w x' y := by
    intro g h w
    induction w with
    | nil => exact fun x x' _ _ _ => ⟨x', rfl⟩
    | cons f w ih =>
      rintro x x' hr hk ⟨y, z, r, t⟩
      obtain ⟨z', r', e1, e2⟩ := hs f x x' z hr hk r
      obtain ⟨y', t'⟩ := ih z z' e1 e2 ⟨y, t⟩
      exact ⟨y', z', r', t'⟩
  exact ⟨one w x x' hr hk, one w x' x hr.symm hk.symm⟩

theorem one_object (s : Steps M) (hs : GoesByWhatIsRead s) (e : NNReal) (C : ℕ → NNReal) {g : ℕ} (x x' : StM M g)
    (hr : readAgainst (M.outs g x.1) = readAgainst (M.outs g x'.1)) (hk : x.2 = x'.2) :
    APFB01.physicalClass (CtOf s e C g) x = APFB01.physicalClass (CtOf s e C g) x' :=
  Quot.sound (funext fun w => propext (and_congr (followed_alike s hs w.2 x x' hr hk) Iff.rfl))

theorem rings_after_read {n : ℕ} (l : List (Hold n)) (z : M.X n) :
    readAgainst (M.outs n (ringsAfter M l z)) = doneTo l (readAgainst (M.outs n z)) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    show readAgainst (M.outs n (ringsAfter M l (M.act n (lift a) z))) = doneTo l (a.act (readAgainst (M.outs n z)))
    rw [ih, M.acts, a_lifted_hold_acts_on_the_readings]

/-- **2. A run walked back is the same object, and nothing was kept,** by any such step. -/
theorem walked_back_for_any_step (s : Steps M) (hs : GoesByWhatIsRead s) (e : NNReal) (C : ℕ → NNReal) {n : ℕ} (w : List (RMove n)) (x : StM M n)
    (hx : x.2 = ∅) : ∀ l ∈ [w ++ rwalkBack w, rwalkBack w ++ w], ∃ y : StM M n, Executes s.R (after (holdsOf l) (Word.nil n)) x y ∧ y.2 = ∅ ∧
      drawn (after (holdsOf l) (Word.nil n)) = ∅ ∧ APFB01.physicalClass (CtOf s e C n) y = APFB01.physicalClass (CtOf s e C n) x := by
  intro l hl
  have h : ract l = 1 := by
    have u := ract_unitary w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [ract_app, ract_back]; exact mul_eq_one_comm.1 u
    · rw [ract_app, ract_back]; exact u
  refine ⟨(ringsAfter M (holdsOf l) x.1, ∅), (after_holds s _ _ _ _ hx).2 rfl, rfl, by rw [after_draws]; rfl, one_object s hs e C _ _ ?_ hx.symm⟩
  show readAgainst (M.outs n (ringsAfter M (holdsOf l) x.1)) = _
  rw [rings_after_read]; apply phases_tell_all; rw [a_run_does_what_its_matrix_does, h, Matrix.one_mulVec]

/-- Two runs are followed alike, by any such step, exactly when they do the same to every reading. -/
theorem followed_alike_exactly_when_they_do_alike (s : Steps M) (hs : GoesByWhatIsRead s) {n : ℕ} (l l' : List (Hold n)) :
    (∀ (v : Word Fr n n) (x : StM M n), x.2 = ∅ → ((∃ y, Executes s.R (after l v) x y) ↔ ∃ y, Executes s.R (after l' v) x y)) ↔
      ∀ o, doneTo l o = doneTo l' o := by
  constructor
  · intro h
    have half : ∀ a b : List (Hold n), (∀ (v : Word Fr n n) (x : StM M n), x.2 = ∅ → (∃ y, Executes s.R (after a v) x y) →
        ∃ y, Executes s.R (after b v) x y) → ∀ o i, doneTo a o i = true → doneTo b o i = true := by
      intro a b hab o i hi
      obtain ⟨x, hx⟩ := M.every n (place o)
      have rx : readAgainst (M.outs n x) = o := by rw [hx, every_combination_is_held]
      have run : ∀ l : List (Hold n), (∃ y, Executes s.R (after l (drawAll [i])) (x, ∅) y) ↔ doneTo l o i = true := fun l => by
        rw [exists_congr fun y => after_holds s l _ (x, ∅) y rfl, drawings]
        simp only [List.mem_singleton, forall_eq]
        rw [rings_after_read, rx]
      exact (run b).1 (hab _ (x, ∅) rfl ((run a).2 hi))
    intro o; funext i
    have a := half l l' (fun v x hx => (h v x hx).1) o i
    have b := half l' l (fun v x hx => (h v x hx).2) o i
    cases h1 : doneTo l o i <;> cases h2 : doneTo l' o i <;> simp_all
  · intro h v x hx
    rw [exists_congr fun y => after_holds s l v x y hx, exists_congr fun y => after_holds s l' v x y hx]
    exact followed_alike s hs v _ _ (by rw [rings_after_read, rings_after_read, h]) rfl

/-- A word that draws nothing does to the rings what it does on the tree. -/
theorem no_drawing_same_rings (s : Steps M) : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM M g) (y : StM M h), drawn w = ∅ → Executes s.R w x y →
    Executes (stepM M) w (x.1, ∅) (y.1, ∅)
  | _, _, Word.nil _, _, _, _, t => by cases t; rfl
  | _, _, Word.cons (Fr.hold a) w, x, y, hw, e => by
      obtain ⟨z, r, t⟩ := e
      refine ⟨(z.1, ∅), ⟨by rw [s.does a x z r], fun o ho => absurd ho (Finset.notMem_empty o)⟩, ?_⟩
      exact no_drawing_same_rings s w z y hw t
  | _, _, Word.cons (Fr.draw o) w, _, _, hw, _ => absurd hw (Finset.insert_ne_empty _ _)

theorem no_drawing_runs (s : Steps M) : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM M g) (y : StM M h), drawn w = ∅ → x.2 = ∅ →
    Executes (stepM M) w x y → Executes s.R w x y
  | _, _, Word.nil _, _, _, _, _, t => t
  | _, _, Word.cons (Fr.hold a) w, x, y, hw, hx, e => by
      obtain ⟨z, r, t⟩ := e
      obtain ⟨z', r'⟩ := s.runs a x hx
      have : z' = z := by rw [r.1]; exact Prod.ext (s.does _ _ _ r') ((s.keepsNone _ _ _ hx r').trans hx.symm)
      exact ⟨z', r', by rw [this]; exact no_drawing_runs s w z y hw (by rw [r.1]; exact hx) t⟩
  | _, _, Word.cons (Fr.draw o) w, _, _, hw, _, _ => absurd hw (Finset.insert_ne_empty _ _)

/-- And a word that draws something is stopped by some preparation, whatever comes after its first drawing. -/
theorem some_preparation_stops_it (s : Steps M) : ∀ {g h : ℕ} (w : Word Fr g h), drawn w ≠ ∅ →
    ∃ q : Outs (g + 1), ∀ x : StM M g, x.2 = ∅ → M.outs g x.1 = q → ¬ ∃ y, Executes s.R w x y
  | _, _, Word.nil _, hw => absurd rfl hw
  | _, _, Word.cons (g := g) (Fr.hold a) w, hw => by
      obtain ⟨q, hq⟩ := some_preparation_stops_it s w hw
      obtain ⟨π, t, hm⟩ := mono_is_rearr a.σ a.b a.c
      refine ⟨fun x => xor (q (π.symm x)) (t (π.symm x)), fun x hx e => ?_⟩
      rintro ⟨y, z, r, u⟩
      refine hq z (s.keepsNone _ _ _ hx r) ?_ ⟨y, u⟩
      rw [s.does _ _ _ r, M.acts, e]
      show mono a.σ a.b a.c _ = q
      rw [← hm]; funext p; simp [rearr]
  | _, _, Word.cons (g := g) (Fr.draw o) w, _ => by
      refine ⟨place fun _ => false, fun x _ e => ?_⟩
      rintro ⟨y, z, r, -⟩
      have := (s.drawnWhereMarked o x).1 ⟨z, r⟩
      rw [e, every_combination_is_held] at this
      exact Bool.noConfusion this

theorem nothing_drawn {n : ℕ} (W : Word Fr n n) (h : resource n ⟨n, W⟩ = ∅) : drawn W = ∅ := by
  by_contra hne
  obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have h2 : recOf o ∈ resource n ⟨n, W⟩ := (kept_iff (pr n W) o).2 ho
  rw [h] at h2; exact absurd h2 (Finset.notMem_empty _)

/-- With nothing drawn it runs from every preparation. -/
theorem no_drawing_always_runs (s : Steps M) : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM M g), drawn w = ∅ → x.2 = ∅ → ∃ y, Executes s.R w x y
  | _, _, Word.nil _, x, _, _ => ⟨x, rfl⟩
  | _, _, Word.cons (Fr.hold a) w, x, hw, hx => by
      obtain ⟨z, r⟩ := s.runs a x hx
      obtain ⟨y, t⟩ := no_drawing_always_runs s w z hw (s.keepsNone _ _ _ hx r)
      exact ⟨y, z, r, t⟩
  | _, _, Word.cons (Fr.draw o) w, _, hw, _ => absurd hw (Finset.insert_ne_empty _ _)

theorem a_common_knock_is_not_read {n : ℕ} (o : Outs (n + 1)) : readAgainst (cknock o) = readAgainst o := by
  refine phases_tell_all (funext fun r => ?_)
  rw [read_against, read_against]
  have k : ∀ i, phases (cknock o) i = Complex.I * phases o i := fun i => by rw [common_knock_num]; rfl
  rw [k, k, star_mul']
  have : Complex.I * star Complex.I = 1 := by simp
  calc Complex.I * phases o r.succ * (star Complex.I * star (phases o 0))
      = (Complex.I * star Complex.I) * (phases o r.succ * star (phases o 0)) := by ring
    _ = _ := by rw [this, one_mul]

theorem nor_any_number_of_them {n : ℕ} (k : ℕ) (o : Outs (n + 1)) : readAgainst (cknock^[k] o) = readAgainst o := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, a_common_knock_is_not_read]

end APFSib.AnyStep
