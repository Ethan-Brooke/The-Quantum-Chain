/-
name: APFSib_What_is_left_is_in_the_class_after_every_set_of_records_exactly_when_every_hold_there_is_is_one_of_the_contexts_own
title: What is left is in the class after every set of records exactly when every hold there is is one of the contexts own
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 To leave one output of a ring as it was is to leave the ring as it was. What the runs that may still be done do to the rings that are left is a context of its own. It is enough to look when one ring is left and when two are. In any context with the common knock some run turns any output over, so that a record stays is the rule and not a consequence.
 Proved here: hold_fixes, ph_inj, its_hold, fixes_the_ring, the_whole_ring_stays, on_phases, row_of_a_recorded, column_of_a_recorded, leaves_by_its_matrix, rest_phases, leaves_nothing, leaves_then, as_one, matrix_of_what_is_left, each_is_a_hold, Has.mul, has_one, Has.pow, has_turns, has_all, alone_left, two_left, one_left_and_two_left, in_the_class_after_every_record_exactly_when_it_has_every_hold, registering_is_not_keeping, turning_alone_does_not_join.
note: Sib 701, passed by Auditor 337. The strict rule of record 271 is laid on completed holds. It is not derived. The recorded values are supplied: nothing here shows that anything is registered, or which outcome. This explains one use of the count in record 193 and does not derive it. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsStillInHoldOnceSomeOutputsOfAContextAreRecorded
import Theorems.Thm_APFSib_The_drawn_example_and_the_sixteen_are_in_the_class_and_two_of_the_sixteen_side_by_side_are_in_it_though_they_cannot_test_every_state

set_option autoImplicit false

namespace APFSib.ItsOwnStates

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open APFSib.FewerMoves (run_form)

open scoped ComplexOrder

variable {n k : ℕ} {F : Context n} {K : Finset (Rd n)}

theorem hold_fixes (H : Hold n) (s : Fin n) (b : Bool) (h : ∀ o, H.act o (s, b) = o (s, b)) : H.σ s = s ∧ H.b s = false ∧ H.c s = false := by
  have h0 := h fun _ => false
  have h1 := h fun q => decide (q = (s, b))
  simp only [Hold.act, mono, Bool.false_xor] at h0 h1
  rw [h0] at h1
  simp only [Bool.xor_false, decide_true, decide_eq_true_eq, Prod.mk.injEq] at h1
  obtain ⟨a, c⟩ := h1
  have hb : H.b s = false := by cases b <;> cases e : H.b s <;> simp_all
  exact ⟨a, hb, by simpa [hb] using h0⟩

theorem ph_inj {a b c d : Bool} (h : ph a b = ph c d) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [ph, Complex.ext_iff] at h ⊢ <;> norm_num at h

/-- the rearrangement that a run of its own is -/
theorem its_hold (u : Own F) : ∃ H : Hold n, ∀ x, F.reads (F.run u.steps x) = H.act (F.reads x) := every_hold_rearranges_the_outputs F u.hold

theorem fixes_the_ring {u : Own F} (h : Leaves u K) {s : Fin n} (hs : ¬ Open K s) (H : Hold n) (hH : ∀ x, F.reads (F.run u.steps x) = H.act (F.reads x)) : H.σ s = s ∧ H.b s = false ∧ H.c s = false := by
  obtain ⟨b, hb⟩ := not_forall.1 hs
  refine hold_fixes H s b fun o => ?_
  obtain ⟨x, rfl⟩ := F.every o
  rw [← hH]; exact h x _ (not_not.1 hb)

/-- **1. A run that leaves one output of a ring as it was leaves the ring as it was** -/
theorem the_whole_ring_stays {u : Own F} (h : Leaves u K) {s : Fin n} (hs : ¬ Open K s) (x : F.X) (b : Bool) : F.reads (F.run u.steps x) (s, b) = F.reads x (s, b) := by
  obtain ⟨H, hH⟩ := its_hold u
  obtain ⟨a, b', c⟩ := fixes_the_ring h hs H hH
  rw [hH]; simp [Hold.act, mono, a, b', c]

theorem on_phases (u : Own F) (x : F.X) : phases (F.reads (F.run u.steps x)) = ract u.word *ᵥ phases (F.reads x) := by rw [u.does, a_run_does_what_its_matrix_does]

/-- so its matrix has a one at that ring and nothing else in the row -/
theorem row_of_a_recorded {u : Own F} (h : Leaves u K) {s : Fin n} (hs : ¬ Open K s) (t : Fin n) : ract u.word s t = if t = s then 1 else 0 := by
  have : (Matrix.of fun a t => if a = s then ract u.word s t else 0 : Matrix (Fin n) (Fin n) ℂ) = Matrix.of fun a t => if a = s then (if t = s then 1 else 0) else 0 := by
    refine settled_by_the_readings _ _ fun o => ?_
    obtain ⟨x, rfl⟩ := F.every o
    funext a
    by_cases ha : a = s
    · subst ha
      have e := congrFun (on_phases u x) a
      have r : phases (F.reads (F.run u.steps x)) a = phases (F.reads x) a := by rw [phases, phases, the_whole_ring_stays h hs, the_whole_ring_stays h hs]
      rw [r] at e
      simp only [mulVec, dotProduct, Matrix.of_apply, if_true] at e ⊢
      rw [← e]; simp
    · simp [mulVec, dotProduct, ha]
  simpa using congrFun (congrFun this s) t

/-- and nothing else in the column -/
theorem column_of_a_recorded {u : Own F} (h : Leaves u K) {s : Fin n} (hs : ¬ Open K s) {a : Fin n} (ha : a ≠ s) : ract u.word a s = 0 := by
  obtain ⟨σ, m, e⟩ := run_form u.word
  have ent : ∀ a t, ract u.word a t = Complex.I ^ m a * if t = σ a then 1 else 0 := fun a t => by rw [e, diagonal_mul]; rfl
  have o := row_of_a_recorded h hs s
  rw [if_pos rfl, ent] at o
  have f : s = σ s := by by_contra c; rw [if_neg c, mul_zero] at o; exact zero_ne_one o
  rw [ent, if_neg, mul_zero]
  intro c
  exact ha (σ.injective (c.symm.trans f))

/-- the other way: a run with such rows leaves what is recorded as it was -/
theorem leaves_by_its_matrix {u : Own F} (h : ∀ s, ¬ Open K s → ∀ t, ract u.word s t = if t = s then 1 else 0) : Leaves u K := fun x ⟨s, b⟩ hi => by
  have e := congrFun (on_phases u x) s
  have hs : ¬ Open K s := fun c => c b hi
  simp only [mulVec, dotProduct, h s hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  obtain ⟨p, q⟩ := ph_inj e
  cases b
  · exact p
  · exact q

variable {e : Fin k ≃ {r : Fin n // Open K r}} {x₀ : F.X}

theorem rest_phases {u : Own F} (h : Leaves u K) (x : F.X) (q : Fin k) :
    phases (F.reads (F.run u.steps x)) (e q).1 = (onTheRest e (ract u.word) *ᵥ fun q => phases (F.reads x) (e q).1) q := by
  rw [on_phases]
  simp only [mulVec, dotProduct, onTheRest, Matrix.submatrix_apply]
  refine (Finset.sum_of_injOn (fun q => (e q).1) ?_ ?_ ?_ ?_).symm
  · exact fun a _ b _ c => e.injective (Subtype.ext c)
  · exact fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  · intro t _ ht
    have c : ¬ Open K t := fun c => ht ⟨e.symm ⟨t, c⟩, by simp, by simp⟩
    rw [column_of_a_recorded h c, zero_mul]
    rintro rfl; exact c (e q).2
  · exact fun _ _ => rfl

theorem leaves_nothing : Leaves (nothing : Own F) K := fun _ _ _ => rfl

theorem leaves_then {u v : Own F} (h : Leaves u K) (h' : Leaves v K) : Leaves (Own.andThen u v) K := fun x i hi => by
  show F.reads (F.run (u.steps ++ v.steps) x) i = _
  rw [run_app, h' _ i hi, h x i hi]

/-- steps of what is left, one after another, are one run of the context's own that can still be done -/
theorem as_one (l : List (afterRecords F K e x₀).Step) : ∃ u : Own F, Leaves u K ∧ ∀ x, ((afterRecords F K e x₀).run l x).1 = F.run u.steps x.1 := by
  induction l with
  | nil => exact ⟨nothing, leaves_nothing, fun _ => rfl⟩
  | cons s l ih =>
    obtain ⟨u, hu, eu⟩ := ih
    refine ⟨Own.andThen s.1 u, leaves_then s.2 hu, fun x => ?_⟩
    have c : (afterRecords F K e x₀).run (s :: l) x = (afterRecords F K e x₀).run l ((afterRecords F K e x₀).does s x) := List.foldl_cons ..
    rw [c, eu]
    exact (run_app s.1.steps u.steps x.1).symm

/-- so each hold of what is left has the matrix of such a run, on the rings that are left -/
theorem matrix_of_what_is_left {w : List (RMove k)} (hw : w ∈ holdsIn (afterRecords F K e x₀)) : ∃ u : Own F, Leaves u K ∧ ract w = onTheRest e (ract u.word) := by
  obtain ⟨l, _, d⟩ := hw
  obtain ⟨u, hu, eu⟩ := as_one l
  refine ⟨u, hu, settled_by_the_readings _ _ fun o => ?_⟩
  obtain ⟨x, rfl⟩ := (afterRecords F K e x₀).every o
  rw [← a_run_does_what_its_matrix_does, ← d]
  funext q
  have := rest_phases (e := e) hu x.1 q
  rw [← eu] at this
  exact this

/-- and each such run is a hold of what is left -/
theorem each_is_a_hold {u : Own F} (h : Leaves u K) : ∃ w ∈ holdsIn (afterRecords F K e x₀), ract w = onTheRest e (ract u.word) := by
  obtain ⟨H, hH⟩ := its_hold u
  have fix : ∀ r, ¬ Open K r → H.σ r = r := fun r hr => (fixes_the_ring h hr H hH).1
  have op : ∀ r, Open K (H.σ r) ↔ Open K r := fun r => by
    constructor
    · intro c; by_contra d; rw [fix r d] at c; exact d c
    · intro c; by_contra d
      have := H.σ.injective (fix _ d)
      rw [this] at d; exact d c
  let σ' : Equiv.Perm (Fin k) := (e.trans (H.σ.subtypePerm op)).trans e.symm
  let H' : Hold k := ⟨σ', fun q => H.b (e q).1, fun q => H.c (e q).1⟩
  have hold : IsHold (afterRecords F K e x₀) ((afterRecords F K e x₀).run [⟨u, h⟩]) := what_rearranges_is_a_hold _ H' fun x => by
    funext ⟨q, b⟩
    show F.reads (F.run u.steps x.1) ((e q).1, b) = xor (F.reads x.1 ((e (σ' q)).1, xor b (H.b (e q).1))) (xor (H.c (e q).1) (b && H.b (e q).1))
    have s : (e (σ' q)).1 = H.σ (e q).1 := by simp [σ']
    rw [hH, s]; rfl
  obtain ⟨w, hw, d⟩ := every_hold_is_among_them (afterRecords F K e x₀) [⟨u, h⟩] hold
  refine ⟨w, hw, settled_by_the_readings _ _ fun o => ?_⟩
  obtain ⟨x, rfl⟩ := (afterRecords F K e x₀).every o
  rw [← a_run_does_what_its_matrix_does, ← d]
  funext q
  exact rest_phases (e := e) h x.1 q

theorem Has.mul {A B : Matrix (Fin n) (Fin n) ℂ} (a : Has F A) (b : Has F B) : Has F (A * B) := by
  obtain ⟨u, rfl⟩ := a; obtain ⟨v, rfl⟩ := b; exact ⟨Own.andThen v u, andThen_word v u⟩

theorem has_one : Has F 1 := ⟨nothing, nothing_word⟩

theorem Has.pow {A : Matrix (Fin n) (Fin n) ℂ} (a : Has F A) (j : ℕ) : Has F (A ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact has_one
  | succ j ih => rw [pow_succ]; exact ih.mul a

theorem has_turns (h : ∀ r, Has F (D r)) (m : Fin n → ℕ) : Has F (diagonal fun a => Complex.I ^ m a) := by
  classical
  have go : ∀ s : Finset (Fin n), Has F (diagonal fun a => if a ∈ s then Complex.I ^ m a else 1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using has_one (F := F)
    | insert a s ha ih =>
      have := ((h a).pow (m a)).mul ih
      convert this using 1
      rw [APFOccupant.RingWords.D, diagonal_pow, diagonal_mul_diagonal]
      congr 1; funext b
      by_cases c : b = a
      · subst c; simp [ha]
      · simp [c]
  simpa using go Finset.univ

theorem has_all (h : ∀ r, Has F (D r)) (h' : ∀ a b, a ≠ b → Has F (P (Equiv.swap a b))) (w : List (RMove n)) : Has F (ract w) := by
  have perm : ∀ σ : Equiv.Perm (Fin n), Has F (P σ) := fun σ => by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => convert has_one (F := F) using 1; ext a b; simp [P, Matrix.one_apply, eq_comm]
    | swap_mul τ a b ab ih =>
      convert ih.mul (h' a b ab) using 1
      ext x y
      simp only [P, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Equiv.Perm.mul_apply]
      rw [Finset.sum_eq_single (τ x) (fun j _ hj => if_neg hj) fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
      by_cases c : y = (Equiv.swap a b) (τ x) <;> simp [c]
  induction w with
  | nil => exact has_one
  | cons m w ih =>
    refine Has.mul ?_ ih
    cases m with
    | knock r => exact h r
    | exch σ => exact perm σ

/-- the ring `r` alone is left -/
theorem alone_left (r : Fin n) : ∃ (K : Finset (Rd n)) (e : Fin 1 ≃ {s : Fin n // Open K s}), (∀ s, Open K s ↔ s = r) ∧ (e 0).1 = r := by
  classical
  let K : Finset (Rd n) := Finset.univ.filter fun i => i.1 ≠ r
  have o : ∀ s, Open K s ↔ s = r := fun s => by simp [Open, K]
  exact ⟨K, ⟨fun _ => ⟨r, (o r).2 rfl⟩, fun _ => 0, fun _ => Subsingleton.elim _ _, fun s => Subtype.ext ((o s.1).1 s.2).symm⟩, o, rfl⟩

/-- two rings are left -/
theorem two_left (a b : Fin n) (ab : a ≠ b) : ∃ (K : Finset (Rd n)) (e : Fin 2 ≃ {s : Fin n // Open K s}), (∀ s, Open K s ↔ s = a ∨ s = b) ∧ (e 0).1 = a ∧ (e 1).1 = b := by
  classical
  let K : Finset (Rd n) := Finset.univ.filter fun i => i.1 ≠ a ∧ i.1 ≠ b
  have o : ∀ s, Open K s ↔ s = a ∨ s = b := fun s => by simp [Open, K]; tauto
  let f : Fin 2 → {s : Fin n // Open K s} := ![⟨a, (o a).2 (Or.inl rfl)⟩, ⟨b, (o b).2 (Or.inr rfl)⟩]
  have bij : Function.Bijective f := by
    constructor
    · intro i j h; fin_cases i <;> fin_cases j <;> simp [f, ab, ab.symm] at h ⊢
    · rintro ⟨s, hs⟩
      rcases (o s).1 hs with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  exact ⟨K, Equiv.ofBijective f bij, o, rfl, rfl⟩

/-- **It is enough to look when one ring is left, and when two are.** If the last ring left can still take the common knock, and any last two left are still one piece, then every hold there is is one
of the context's own -/
theorem one_left_and_two_left (one : ∀ (K : Finset (Rd n)) (e : Fin 1 ≃ {r : Fin n // Open K r}), ∃ x₀ : F.X, ∃ w ∈ holdsIn (afterRecords F K e x₀), ract w = Complex.I • 1)
    (two : ∀ (K : Finset (Rd n)) (e : Fin 2 ≃ {r : Fin n // Open K r}), ∃ x₀ : F.X, OnePiece (holdsIn (afterRecords F K e x₀))) : ∀ w : List (RMove n), Has F (ract w) := by
  have turn : ∀ r, Has F (D r) := fun r => by
    obtain ⟨K, e, o, e0⟩ := alone_left r
    obtain ⟨x₀, w, hw, hI⟩ := one K e
    obtain ⟨u, hu, m⟩ := matrix_of_what_is_left hw
    refine ⟨u, ?_⟩
    have rr : ract u.word r r = Complex.I := by
      have := congrFun (congrFun (m.symm.trans hI) 0) 0
      simpa [onTheRest, e0] using this
    ext s t
    by_cases hs : s = r
    · subst hs
      by_cases ht : t = s
      · subst ht; rw [rr]; simp [APFOccupant.RingWords.D]
      · rw [column_of_a_recorded hu (fun c => ht ((o t).1 c)) (Ne.symm ht)]; simp [APFOccupant.RingWords.D, Ne.symm ht]
    · rw [row_of_a_recorded hu fun c => hs ((o s).1 c)]
      by_cases ht : t = s
      · subst ht; simp [APFOccupant.RingWords.D, Function.update_of_ne hs]
      · simp [APFOccupant.RingWords.D, ht, Ne.symm ht]
  have swap : ∀ a b, a ≠ b → Has F (P (Equiv.swap a b)) := fun a b ab => by
    obtain ⟨K, e, o, e0, e1⟩ := two_left a b ab
    obtain ⟨x₀, op⟩ := two K e
    have : ∃ w ∈ holdsIn (afterRecords F K e x₀), ract w * Matrix.single 0 0 1 ≠ Matrix.single 0 0 1 * ract w := by
      by_contra c
      push Not at c
      obtain ⟨z, hz⟩ := op (Matrix.single 0 0 1) c
      have z0 := congrFun (congrFun hz 0) 0
      have z1 := congrFun (congrFun hz 1) 1
      simp at z0 z1
      rw [← z1] at z0; exact one_ne_zero z0
    obtain ⟨w, hw, ne⟩ := this
    obtain ⟨u, hu, m⟩ := matrix_of_what_is_left hw
    obtain ⟨σ, j, form⟩ := run_form u.word
    have ent : ∀ s t, ract u.word s t = Complex.I ^ j s * if t = σ s then 1 else 0 := fun s t => by rw [form, diagonal_mul]; rfl
    have fix : ∀ s, s ≠ a → s ≠ b → σ s = s := fun s sa sb => by
      have := row_of_a_recorded hu (s := s) (fun c => ((o s).1 c).elim sa sb) s
      rw [if_pos rfl, ent] at this
      by_contra c; rw [if_neg fun c' => c c'.symm, mul_zero] at this; exact zero_ne_one this
    have hσ : σ = Equiv.swap a b := by
      have go : σ a = b → σ = Equiv.swap a b := fun h => by
        have hb : σ b = a := by
          by_contra c
          have d : σ b ≠ b := fun d => ab (σ.injective (h.trans d.symm))
          exact d (σ.injective (fix (σ b) c d))
        ext s
        by_cases sa : s = a
        · subst sa; rw [h, Equiv.swap_apply_left]
        · by_cases sb : s = b
          · subst sb; rw [hb, Equiv.swap_apply_right]
          · rw [fix s sa sb, Equiv.swap_apply_of_ne_of_ne sa sb]
      by_cases h : σ a = b
      · exact go h
      · exfalso
        have ha : σ a = a := by
          by_contra d
          exact d (σ.injective (fix (σ a) d h))
        have hb : σ b = b := by
          by_contra d
          have : σ b ≠ a := fun c => ab (σ.injective (ha.trans c.symm))
          exact d (σ.injective (fix (σ b) this d))
        apply ne
        rw [m]
        ext p q
        fin_cases p <;> fin_cases q <;> simp [onTheRest, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, e0, e1, ent, ha, hb, ab, ab.symm]
    have inv := (has_turns turn fun s => 3 * j s).mul ⟨u, rfl⟩
    convert inv using 1
    rw [form, ← Matrix.mul_assoc, diagonal_mul_diagonal, hσ]
    have : (fun s => Complex.I ^ (3 * j s) * Complex.I ^ j s) = fun _ : Fin n => (1 : ℂ) := funext fun s => by
      rw [← pow_add, show 3 * j s + j s = 4 * j s by ring, pow_mul, Complex.I_pow_four, one_pow]
    rw [this, diagonal_one, Matrix.one_mul]
  exact has_all turn swap

/-- **2. What is left is in the class after every set of records exactly when every hold there is is one of the context's own** -/
theorem in_the_class_after_every_record_exactly_when_it_has_every_hold :
    (∀ (K : Finset (Rd n)) (k : ℕ) (e : Fin k ≃ {r : Fin n // Open K r}) (x₀ : F.X), InClass (afterRecords F K e x₀)) ↔ ∀ w : List (RMove n), Has F (ract w) := by
  constructor
  · intro stay
    obtain ⟨x₀, _⟩ := F.every fun _ => true
    exact one_left_and_two_left (fun K e => ⟨x₀, (stay K 1 e x₀).knock⟩) fun K e => ⟨x₀, (stay K 2 e x₀).onePiece⟩
  · intro all K k e x₀
    classical
    have turn : ∀ r, Has F (D r) := fun r => by have := all [.knock r]; simpa [ract, rmat] using this
    have swap : ∀ a b, Has F (P (Equiv.swap a b)) := fun a b => by have := all [.exch (Equiv.swap a b)]; simpa [ract, rmat] using this
    constructor
    · obtain ⟨u, hu⟩ := has_turns turn fun a => if Open K a then 1 else 0
      have l : Leaves u K := leaves_by_its_matrix fun s hs t => by rw [hu, diagonal_apply]; simp [hs, eq_comm]
      obtain ⟨w, hw, m⟩ := each_is_a_hold (e := e) (x₀ := x₀) l
      refine ⟨w, hw, ?_⟩
      rw [m, hu]; ext p q
      simp only [onTheRest, Matrix.submatrix_apply, diagonal_apply, Matrix.smul_apply, Matrix.one_apply, if_pos (e p).2, pow_one, smul_eq_mul]
      by_cases c : p = q
      · subst c; simp
      · rw [if_neg fun d => c (e.injective (Subtype.ext d)), if_neg c, mul_zero]
    · intro M hM
      have off : ∀ p q, p ≠ q → M p q = 0 := fun p q pq => by
        obtain ⟨u, hu⟩ := turn (e p).1
        have l : Leaves u K := leaves_by_its_matrix fun s hs t => by
          have : s ≠ (e p).1 := fun c => hs (c ▸ (e p).2)
          rw [hu, APFOccupant.RingWords.D, diagonal_apply, Function.update_of_ne this]; simp [eq_comm]
        obtain ⟨w, hw, m⟩ := each_is_a_hold (e := e) (x₀ := x₀) l
        have c := hM w hw
        have d : ract w = diagonal fun q => if q = p then Complex.I else 1 := by
          rw [m, hu]; ext x y
          simp only [onTheRest, Matrix.submatrix_apply, APFOccupant.RingWords.D, diagonal_apply]
          by_cases xy : x = y
          · subst xy
            by_cases xp : x = p
            · subst xp; simp
            · rw [if_pos rfl, if_pos rfl, if_neg xp, Function.update_of_ne fun c => xp (e.injective (Subtype.ext c))]; rfl
          · rw [if_neg fun d => xy (e.injective (Subtype.ext d)), if_neg xy]
        rw [d] at c
        have := congrFun (congrFun c p) q
        rw [diagonal_mul, mul_diagonal, if_pos rfl, if_neg pq.symm, mul_one] at this
        have z : (Complex.I - 1) * M p q = 0 := by rw [sub_mul, this, one_mul, sub_self]
        refine (mul_eq_zero.1 z).resolve_left fun c => ?_
        have := congrArg Complex.re c; simp at this
      have same : ∀ p q, M p p = M q q := fun p q => by
        by_cases pq : p = q
        · rw [pq]
        obtain ⟨u, hu⟩ := swap (e p).1 (e q).1
        have l : Leaves u K := leaves_by_its_matrix fun s hs t => by
          have a : s ≠ (e p).1 := fun c => hs (c ▸ (e p).2)
          have b : s ≠ (e q).1 := fun c => hs (c ▸ (e q).2)
          rw [hu]; simp [P, Equiv.swap_apply_of_ne_of_ne a b]
        obtain ⟨w, hw, m⟩ := each_is_a_hold (e := e) (x₀ := x₀) l
        have c := congrFun (congrFun (hM w hw) p) q
        have row : ∀ y, ract w p y = if y = q then 1 else 0 := fun y => by
          rw [m, hu]; simp only [onTheRest, Matrix.submatrix_apply, P, Matrix.of_apply, Equiv.swap_apply_left]
          by_cases yq : y = q
          · subst yq; simp
          · rw [if_neg fun d => yq (e.injective (Subtype.ext d)), if_neg yq]
        have col : ract w p q = 1 := by rw [row, if_pos rfl]
        rw [Matrix.mul_apply, Matrix.mul_apply] at c
        simp only [row, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at c
        rw [Finset.sum_eq_single p (fun y _ hy => by rw [off p y (Ne.symm hy), zero_mul]) (fun h => absurd (Finset.mem_univ _) h), col, mul_one] at c
        exact c.symm
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨0, by ext p; exact p.elim0⟩
      · refine ⟨M ⟨0, hk⟩ ⟨0, hk⟩, ?_⟩
        ext p q
        by_cases pq : p = q
        · subst pq; rw [same p ⟨0, hk⟩]; simp
        · rw [off p q pq]; simp [pq]

/-- **Registering is not yet keeping.** In any context that can do the common knock, every output there is can be turned over by a run of the context's own. So that a recorded output stays as it
was does not follow from its being registered. It is the rule that says so -/
theorem registering_is_not_keeping (h : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) : ∃ u : Own F, ∀ (x : F.X) (i : Rd n), F.reads (F.run u.steps x) i = !F.reads x i := by
  obtain ⟨w, hw, e⟩ := h
  obtain ⟨c, hc⟩ := own_of hw
  refine ⟨Own.andThen c c, fun x i => ?_⟩
  have m : phases (F.reads (F.run (Own.andThen c c).steps x)) = phases (fun j => !F.reads x j) := by
    rw [on_phases, andThen_word, hc, e]
    funext r
    have q : (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Complex.I • 1) = (-1 : ℂ) • 1 := by rw [smul_mul_smul_comm, Complex.I_mul_I, Matrix.one_mul]
    rw [q, smul_mulVec, one_mulVec, Pi.smul_apply]
    simp only [phases]
    cases F.reads x (r, false) <;> cases F.reads x (r, true) <;> simp [ph]
  exact congrFun (APFSib.K2OnTheOccupant.phases_tell_all m) i

/-- and where all that can still be done is to turn rings where they stand, two rings or more are not one piece -/
theorem turning_alone_does_not_join (hk : 2 ≤ k) {A : Set (List (RMove k))} (h : ∀ w ∈ A, ∃ d : Fin k → ℂ, ract w = diagonal d) : ¬ OnePiece A := fun op => by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  obtain ⟨c, hc⟩ := op (diagonal fun i => if i = a then 1 else 0) fun w hw => by
    obtain ⟨d, hd⟩ := h w hw
    rw [hd, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
  have ha := congrFun (congrFun hc a) a
  have hb := congrFun (congrFun hc b) b
  have ne : b ≠ a := by simp [a, b]
  simp [ne] at ha hb
  rw [← hb] at ha; exact one_ne_zero ha

end APFSib.ItsOwnStates
