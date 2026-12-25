/-
name: APFSib_In_a_form_of_rings_and_movers_drawn_in_marks_each_crossing_settles_again_and_it_knocks_one_ring_or_moves_the_rings_as_its_mover_says_and_nothing_else
title: In a form of rings and movers drawn in marks each crossing settles again and it knocks one ring or moves the rings as its mover says and nothing else
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Rings of the eight-mark modulator, each with a line of its own, and movers, are drawn as crosses over marks and lines. Each line is worked in four stages and let settle after each. From a settled form a ring line knocks that ring once, and a mover line moves the rings. The outputs tell the settled form.
 Proved here: own1, own2, own3, own4, still, shut_reads_nothing, mover1, mover2, mover3, mover4, iterate_along, together_none, together_one, own_phase, mover_phase, own_stages, an_own_step_is_one_knock, mover_stages, a_movers_step_moves_the_rings, the_ring_is_the_modulator, a_settled_ring, a_settled_mover, brings_nothing_with_the_line_at_rest, settled_is_told_by_the_outputs, a_rest_is_settled, run_cons, run_append, a_step_on_a_rest, a_run_on_a_rest, a_run_leaves_it_settled, no_mark_tells_which_run_was_taken, own_over, mover_over1, mover_over2, mover_over3, own_phase_over, mover_phase_over, each_crossing_settles.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RingsAndMoversDrawnInMarksWithTheLinesThatAreCrossedAndTheStagesOfACrossing

set_option autoImplicit false

namespace APFSib.TheMoverDrawn

variable {N m : ℕ}

variable (τ : Fin m → Equiv.Perm (Fin N))

theorem own1 : ∀ p : Out, ∀ t < 12, ((pair true false)^[t] (ringRest p, liftRest p)).2.brings = .none ∧
    (pair true false)^[12] (ringRest p, liftRest p) = (ringShut p, liftRest p) := by decide +kernel

theorem own2 : ∀ p : Out, ∀ t < 12, ((pair true true)^[t] (ringShut p, liftRest p)).2.brings = .none ∧
    (pair true true)^[12] (ringShut p, liftRest p) = (ringPassed p, liftRest (on p)) := by decide +kernel

theorem own3 : ∀ p : Out, ∀ t < 12, ((pair true false)^[t] (ringPassed p, liftRest (on p))).2.brings = .none ∧
    (pair true false)^[12] (ringPassed p, liftRest (on p)) = (ringStopped p, liftRest (on p)) := by decide +kernel

theorem own4 : ∀ p : Out, ∀ t < 12, ((pair false false)^[t] (ringStopped p, liftRest (on p))).2.brings = .none ∧
    (pair false false)^[12] (ringStopped p, liftRest (on p)) = (ringRest (on p), liftRest (on p)) := by decide +kernel

theorem still : ∀ p : Out, ringStep false false .none (ringRest p) = ringRest p ∧ liftStep false false (ringRest p).seen (liftRest p) = liftRest p ∧
    (liftRest p).brings = .none := by decide +kernel

/-- while the first gate is shut a mover reads nothing: what stands there makes no difference -/
theorem shut_reads_nothing (pass : Bool) (v w : Seen) (l : Lift) : liftStep true pass v l = liftStep true pass w l := rfl

theorem mover1 : ∀ p q : Out, ∀ t < 12, ((three false)^[t] (liftRest q, ringRest p, liftRest p)).2.2.brings = .none ∧
    (three false)^[12] (liftRest q, ringRest p, liftRest p) = (liftShut q, ringRest p, liftRest p) := by decide +kernel

theorem mover2 : ∀ p q : Out, ∀ t < 12, ((three true)^[t] (liftShut q, ringRest p, liftRest p)).2.2.brings = .none ∧
    (three true)^[12] (liftShut q, ringRest p, liftRest p) = (liftPassed q, ringRest q, liftRest q) := by decide +kernel

theorem mover3 : ∀ q : Out, ∀ t < 12, ((three false)^[t] (liftPassed q, ringRest q, liftRest q)).2.2.brings = .none ∧
    (three false)^[12] (liftPassed q, ringRest q, liftRest q) = (liftStopped q, ringRest q, liftRest q) := by decide +kernel

theorem mover4 : ∀ q q' : Out, ∀ t < 12, ((liftStep false false (ringRest q').seen)^[t] (liftStopped q)).brings = .none ∧
    (liftStep false false (ringRest q').seen)^[12] (liftStopped q) = liftRest q' := by decide +kernel

theorem iterate_along {α : Type*} {f : α → α} {G : ℕ → α} (k : ℕ) (h : ∀ t < k, f (G t) = G (t + 1)) : f^[k] (G 0) = G k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih fun t ht => h t (by omega), h k (by omega)]

theorem together_none {f : Fin m → Force} (h : ∀ j, f j = .none) : together f = .none := by simp [together, h, Force.none]

theorem together_one {f : Fin m → Force} (j₀ : Fin m) (h : ∀ j, j ≠ j₀ → f j = .none) : together f = f j₀ := by
  have one : ∀ g : Force → Bool, g .none = false → decide (∃ j, g (f j) = true) = g (f j₀) := fun g hg => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun hj => ⟨j₀, hj⟩⟩
    by_cases e : j = j₀
    · exact e ▸ hj
    · rw [h j e, hg] at hj; exact absurd hj (by simp)
  simp only [together]
  rw [one Force.Sa rfl, one Force.Ra rfl, one Force.S3 rfl, one Force.R3 rfl, one Force.S7 rfl, one Force.R7 rfl]

/-- one crossing of a ring's own lines, `k` redrawings on -/
theorem own_phase (k : ℕ) (L : Lines N m) (r₀ : Fin N) (shut pass : Bool) (p : Fin N → Out) (c : Ring) (l : Lift)
    (h1 : ∀ k, L.shut k = if k = .inl r₀ then shut else false) (h2 : ∀ k, L.pass k = if k = .inl r₀ then pass else false)
    (hb : ∀ t < k, ((pair shut pass)^[t] (c, l)).2.brings = .none) :
    (redraw τ L)^[k] (fun r => (if r = r₀ then c else ringRest (p r), fun j => if τ j r = r₀ then l else liftRest (p (τ j r)))) =
      fun r => (if r = r₀ then ((pair shut pass)^[k] (c, l)).1 else ringRest (p r),
        fun j => if τ j r = r₀ then ((pair shut pass)^[k] (c, l)).2 else liftRest (p (τ j r))) := by
  refine iterate_along (f := redraw τ L) (G := fun t => fun r => (if r = r₀ then ((pair shut pass)^[t] (c, l)).1 else ringRest (p r),
        fun j => if τ j r = r₀ then ((pair shut pass)^[t] (c, l)).2 else liftRest (p (τ j r)))) k fun t ht => ?_
  funext r
  have none : (together fun j => (if τ j r = r₀ then ((pair shut pass)^[t] (c, l)).2 else liftRest (p (τ j r))).brings) = .none :=
    together_none fun j => by split_ifs; exacts [hb t ht, (still _).2.2]
  refine Prod.ext ?_ (funext fun j => ?_)
  · show ringStep _ _ (together _) _ = _
    rw [none, h1, h2]
    by_cases e : r = r₀
    · subst e; simp only [if_true, Function.iterate_succ_apply']; rfl
    · rw [if_neg (by simpa using e), if_neg (by simpa using e)]; simp only [if_neg e]; exact (still _).1
  · show liftStep _ _ _ _ = _
    rw [h1, h2, if_neg (by simp), if_neg (by simp)]
    by_cases e : τ j r = r₀
    · simp only [e, if_true, Function.iterate_succ_apply']; rfl
    · simp only [if_neg e]; exact (still _).2.1

/-- one crossing of a mover's lines, `k` redrawings on -/
theorem mover_phase (k : ℕ) (L : Lines N m) (j₀ : Fin m) (shut pass : Bool) (A : ℕ → Fin N → Lift) (C : ℕ → Fin N → Ring) (F : ℕ → Fin N → Lift)
    (h1 : ∀ k, L.shut k = if k = .inr j₀ then shut else false) (h2 : ∀ k, L.pass k = if k = .inr j₀ then pass else false)
    (hF : ∀ t < k, ∀ r, (F t r).brings = .none) (hC : ∀ t < k, ∀ r, ringStep false false (A t r).brings (C t r) = C (t + 1) r)
    (hA : ∀ t < k, ∀ r, liftStep shut pass (C t (τ j₀ r)).seen (A t r) = A (t + 1) r)
    (hS : ∀ t < k, ∀ r, liftStep false false (C t r).seen (F t r) = F (t + 1) r) :
    (redraw τ L)^[k] (fun r => (C 0 r, fun j => if j = j₀ then A 0 r else F 0 (τ j r))) = fun r => (C k r, fun j => if j = j₀ then A k r else F k (τ j r)) := by
  refine iterate_along (f := redraw τ L) (G := fun t => fun r => (C t r, fun j => if j = j₀ then A t r else F t (τ j r))) k fun t ht => ?_
  funext r
  have one : (together fun j => (if j = j₀ then A t r else F t (τ j r)).brings) = (A t r).brings := by
    rw [together_one j₀ fun j e => by simp only [if_neg e]; exact hF t ht _]; simp
  refine Prod.ext ?_ (funext fun j => ?_)
  · show ringStep _ _ (together _) _ = _
    rw [one, h1, h2, if_neg (by simp), if_neg (by simp)]; exact hC t ht r
  · show liftStep _ _ _ _ = _
    rw [h1, h2]
    by_cases e : j = j₀
    · subst e; simp only [if_true]; exact hA t ht r
    · rw [if_neg (by simpa using e), if_neg (by simpa using e)]; simp only [if_neg e]; exact hS t ht _

theorem own_stages (r₀ : Fin N) (p : Fin N → Out) :
    rest τ p = ownStage τ r₀ p (ringRest (p r₀)) (liftRest (p r₀)) ∧
    settle τ (shutAt (.inl r₀)) (ownStage τ r₀ p (ringRest (p r₀)) (liftRest (p r₀))) = ownStage τ r₀ p (ringShut (p r₀)) (liftRest (p r₀)) ∧
    settle τ (passAt (.inl r₀)) (ownStage τ r₀ p (ringShut (p r₀)) (liftRest (p r₀))) = ownStage τ r₀ p (ringPassed (p r₀)) (liftRest (on (p r₀))) ∧
    settle τ (shutAt (.inl r₀)) (ownStage τ r₀ p (ringPassed (p r₀)) (liftRest (on (p r₀)))) = ownStage τ r₀ p (ringStopped (p r₀)) (liftRest (on (p r₀))) ∧
    settle τ quiet (ownStage τ r₀ p (ringStopped (p r₀)) (liftRest (on (p r₀)))) = ownStage τ r₀ p (ringRest (on (p r₀))) (liftRest (on (p r₀))) := by
  have start : rest τ p = fun r => (if r = r₀ then ringRest (p r₀) else ringRest (p r), fun j => if τ j r = r₀ then liftRest (p r₀) else liftRest (p (τ j r))) := by
    funext r
    refine Prod.ext ?_ (funext fun j => ?_)
    · show ringRest _ = _
      by_cases e : r = r₀
      · simp [e]
      · simp [e]
    · show liftRest _ = _
      by_cases e : τ j r = r₀
      · simp [e]
      · simp [e]
  have e1 := own_phase τ 12 (shutAt (.inl r₀)) r₀ true false p (ringRest (p r₀)) (liftRest (p r₀)) (fun k => by simp [shutAt]) (fun k => by simp [shutAt]) fun t ht => (own1 _ t ht).1
  have e2 := own_phase τ 12 (passAt (.inl r₀)) r₀ true true p (ringShut (p r₀)) (liftRest (p r₀)) (fun k => by simp [passAt]) (fun k => by simp [passAt]) fun t ht => (own2 _ t ht).1
  have e3 := own_phase τ 12 (shutAt (.inl r₀)) r₀ true false p (ringPassed (p r₀)) (liftRest (on (p r₀))) (fun k => by simp [shutAt]) (fun k => by simp [shutAt]) fun t ht => (own3 _ t ht).1
  have e4 := own_phase τ 12 quiet r₀ false false p (ringStopped (p r₀)) (liftRest (on (p r₀))) (fun k => by simp [quiet]) (fun k => by simp [quiet]) fun t ht => (own4 _ t ht).1
  rw [(own1 _ 0 (by decide)).2] at e1
  rw [(own2 _ 0 (by decide)).2] at e2
  rw [(own3 _ 0 (by decide)).2] at e3
  rw [(own4 _ 0 (by decide)).2] at e4
  exact ⟨start, e1, e2, e3, e4⟩

/-- **A ring's own step is one knock of that ring, mark for mark,** and every other mark is as it was, or follows. -/
theorem an_own_step_is_one_knock (r₀ : Fin N) (p : Fin N → Out) : step τ (.inl r₀) (rest τ p) = rest τ (Function.update p r₀ (on (p r₀))) := by
  obtain ⟨start, e1, e2, e3, e4⟩ := own_stages τ r₀ p
  rw [step, start, e1, e2, e3, e4]
  funext r
  refine Prod.ext ?_ (funext fun j => ?_)
  · show _ = ringRest _
    by_cases e : r = r₀
    · simp [e, ownStage]
    · simp [e, ownStage, Function.update_of_ne]
  · show _ = liftRest _
    by_cases e : τ j r = r₀
    · simp [e, ownStage]
    · simp [e, ownStage, Function.update_of_ne]

theorem mover_stages (j₀ : Fin m) (p : Fin N → Out) :
    rest τ p = (fun r => (ringRest (p r), fun j => if j = j₀ then liftRest (p (τ j₀ r)) else liftRest (p (τ j r)))) ∧
    settle τ (shutAt (.inr j₀)) (fun r => (ringRest (p r), fun j => if j = j₀ then liftRest (p (τ j₀ r)) else liftRest (p (τ j r)))) =
      (fun r => (ringRest (p r), fun j => if j = j₀ then liftShut (p (τ j₀ r)) else liftRest (p (τ j r)))) ∧
    settle τ (passAt (.inr j₀)) (fun r => (ringRest (p r), fun j => if j = j₀ then liftShut (p (τ j₀ r)) else liftRest (p (τ j r)))) =
      moverStage τ j₀ (p ∘ τ j₀) liftPassed ∧
    settle τ (shutAt (.inr j₀)) (moverStage τ j₀ (p ∘ τ j₀) liftPassed) = moverStage τ j₀ (p ∘ τ j₀) liftStopped ∧
    settle τ quiet (moverStage τ j₀ (p ∘ τ j₀) liftStopped) =
      (fun r => (ringRest (p (τ j₀ r)), fun j => if j = j₀ then liftRest (p (τ j₀ (τ j₀ r))) else liftRest (p (τ j₀ (τ j r))))) := by
  have it : ∀ {α : Type} (f : α → α) (t : ℕ) (x : α), f (f^[t] x) = f^[t + 1] x := fun f t x => (Function.iterate_succ_apply' f t x).symm
  have start : rest τ p = fun r => (ringRest (p r), fun j => if j = j₀ then liftRest (p (τ j₀ r)) else liftRest (p (τ j r))) := by
    funext r
    refine Prod.ext rfl (funext fun j => ?_)
    show liftRest _ = _
    by_cases e : j = j₀
    · subst e; simp
    · simp [e]
  have e1 := mover_phase τ 12 (shutAt (.inr j₀)) j₀ true false
    (fun t r => ((three false)^[t] (liftRest (p (τ j₀ r)), ringRest (p r), liftRest (p r))).1) (fun t r => ((three false)^[t] (liftRest (p (τ j₀ r)), ringRest (p r), liftRest (p r))).2.1)
    (fun t r => ((three false)^[t] (liftRest (p (τ j₀ r)), ringRest (p r), liftRest (p r))).2.2) (fun k => by simp [shutAt]) (fun k => by simp [shutAt])
    (fun t ht r => (mover1 _ _ t ht).1) (fun t _ r => by rw [← it]; rfl) (fun t _ r => by rw [← it]; rfl) (fun t _ r => by rw [← it]; rfl)
  have e2 := mover_phase τ 12 (passAt (.inr j₀)) j₀ true true
    (fun t r => ((three true)^[t] (liftShut (p (τ j₀ r)), ringRest (p r), liftRest (p r))).1) (fun t r => ((three true)^[t] (liftShut (p (τ j₀ r)), ringRest (p r), liftRest (p r))).2.1)
    (fun t r => ((three true)^[t] (liftShut (p (τ j₀ r)), ringRest (p r), liftRest (p r))).2.2) (fun k => by simp [passAt]) (fun k => by simp [passAt])
    (fun t ht r => (mover2 _ _ t ht).1) (fun t _ r => by rw [← it]; rfl) (fun t _ r => by rw [← it]; rfl) (fun t _ r => by rw [← it]; rfl)
  have e3 := mover_phase τ 12 (shutAt (.inr j₀)) j₀ true false
    (fun t r => ((three false)^[t] (liftPassed (p (τ j₀ r)), ringRest (p (τ j₀ r)), liftRest (p (τ j₀ r)))).1)
    (fun t r => ((three false)^[t] (liftPassed (p (τ j₀ r)), ringRest (p (τ j₀ r)), liftRest (p (τ j₀ r)))).2.1)
    (fun t r => ((three false)^[t] (liftPassed (p (τ j₀ r)), ringRest (p (τ j₀ r)), liftRest (p (τ j₀ r)))).2.2) (fun k => by simp [shutAt]) (fun k => by simp [shutAt])
    (fun t ht r => (mover3 _ t ht).1) (fun t _ r => by rw [← it]; rfl) (fun t _ r => by rw [← it]; rfl) (fun t _ r => by rw [← it]; rfl)
  have e4 := mover_phase τ 12 quiet j₀ false false
    (fun t r => (liftStep false false (ringRest (p (τ j₀ (τ j₀ r)))).seen)^[t] (liftStopped (p (τ j₀ r)))) (fun _ r => ringRest (p (τ j₀ r)))
    (fun _ r => liftRest (p (τ j₀ r))) (fun k => by simp [quiet]) (fun k => by simp [quiet])
    (fun t ht r => (still _).2.2) (fun t ht r => by rw [(mover4 _ _ t ht).1]; exact (still _).1) (fun t _ r => by rw [← it]) (fun t _ r => (still _).2.1)
  simp only [(mover1 _ _ 0 (by decide)).2, Function.iterate_zero, id] at e1
  simp only [(mover2 _ _ 0 (by decide)).2, Function.iterate_zero, id] at e2
  simp only [(mover3 _ 0 (by decide)).2, Function.iterate_zero, id] at e3
  simp only [(mover4 _ _ 0 (by decide)).2, Function.iterate_zero, id] at e4
  exact ⟨start, e1, e2, e3, e4⟩

/-- **A mover's step gives each ring what the ring it follows held, mark for mark,** all at once, and nothing else is left anywhere. -/
theorem a_movers_step_moves_the_rings (j₀ : Fin m) (p : Fin N → Out) : step τ (.inr j₀) (rest τ p) = rest τ (p ∘ τ j₀) := by
  obtain ⟨start, e1, e2, e3, e4⟩ := mover_stages τ j₀ p
  rw [step, start, e1, e2, e3, e4]
  funext r
  refine Prod.ext rfl (funext fun j => ?_)
  show _ = liftRest _
  by_cases e : j = j₀
  · subst e; simp
  · simp [e]

/-- **The ring is Spencer-Brown's.** While no mover passes, its eight marks are redrawn as his eight are, on the side they are given. -/
theorem the_ring_is_the_modulator (shut pass : Bool) (x : Ring) :
    let y := ringStep shut pass .none x
    (![y.s0, y.s1, y.s2, y.s3, y.s4, y.s5, y.s6, y.s7] : Fin 8 → Bool) = LawsOfForm.eightStep x.a ![x.s0, x.s1, x.s2, x.s3, x.s4, x.s5, x.s6, x.s7] := by
  funext i
  fin_cases i <;> simp [ringStep, cross, LawsOfForm.eightStep, LawsOfForm.nor2, Force.none]

theorem a_settled_ring (x : Ring) (h : ringStep false false .none x = x) : x = ringRest (x.s3, x.s7) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, a, na, ks, kr, q, nq, nk, SA, RA⟩ := x
  simp only [ringStep, cross, Force.none, Ring.mk.injEq, List.any_cons, List.any_nil, id, Bool.or_false, Bool.false_or, Bool.not_false] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, ha, hna, hks, hkr, hq, hnq, hnk, hSA, hRA⟩ := h
  subst hnk
  simp only [Bool.true_or, Bool.not_true] at hSA hRA
  subst hSA hRA
  cases a <;> cases s2 <;> cases s3 <;> cases s6 <;> cases s7 <;> simp_all [ringRest]

theorem a_settled_mover (p : Out) (l : Lift) (h : liftStep false false (ringRest p).seen l = l) : l = liftRest p := by
  obtain ⟨gsa, gra, ba, nba, gs3, gr3, b3, nb3, gs7, gr7, b7, nb7, np, Sa, Ra, S3, R3, S7, R7⟩ := l
  obtain ⟨p3, p7⟩ := p
  simp only [liftStep, cross, ringRest, Ring.seen, Lift.mk.injEq, List.any_cons, List.any_nil, id, Bool.or_false, Bool.false_or, Bool.not_false] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := h
  subst h13
  cases p3 <;> cases p7 <;> simp_all [liftRest]

theorem brings_nothing_with_the_line_at_rest {v : Seen} {l : Lift} {shut : Bool} (h : liftStep shut false v l = l) : l.brings = .none := by
  have hp : l.np = true := by rw [← h]; rfl
  have a : l.Sa = false := by rw [← h]; simp [liftStep, cross, hp]
  have b : l.Ra = false := by rw [← h]; simp [liftStep, cross, hp]
  have c : l.S3 = false := by rw [← h]; simp [liftStep, cross, hp]
  have d : l.R3 = false := by rw [← h]; simp [liftStep, cross, hp]
  have e : l.S7 = false := by rw [← h]; simp [liftStep, cross, hp]
  have f : l.R7 = false := by rw [← h]; simp [liftStep, cross, hp]
  simp [Lift.brings, a, b, c, d, e, f, Force.none]

/-- **What is settled is told by the outputs alone, mark for mark.** So once it is settled, no mark anywhere in the form tells which steps were taken, how many, or in what
order, past what the listed outputs tell. -/
theorem settled_is_told_by_the_outputs (x : Form N m) : Settled τ x ↔ x = rest τ (outOf x) := by
  constructor
  · intro h
    have hl : ∀ r j, liftStep false false (x (τ j r)).1.seen ((x r).2 j) = (x r).2 j := fun r j => congrFun (congrArg Prod.snd (congrFun h r)) j
    have hr : ∀ r, ringStep false false .none (x r).1 = (x r).1 := fun r => by
      have := congrArg Prod.fst (congrFun h r)
      rwa [redraw, together_none fun j => brings_nothing_with_the_line_at_rest (hl r j)] at this
    have ring : ∀ r, (x r).1 = ringRest (outOf x r) := fun r => a_settled_ring _ (hr r)
    funext r
    refine Prod.ext (ring r) (funext fun j => a_settled_mover _ _ ?_)
    rw [← ring]; exact hl r j
  · intro h
    rw [h]
    funext r
    refine Prod.ext ?_ (funext fun j => (still _).2.1)
    have z : (together fun j => ((rest τ (outOf x) r).2 j).brings) = .none := together_none fun j => (still _).2.2
    show ringStep _ _ (together fun j => ((rest τ (outOf x) r).2 j).brings) _ = _
    rw [z]; exact (still _).1

theorem a_rest_is_settled (p : Fin N → Out) : Settled τ (rest τ p) := (settled_is_told_by_the_outputs τ _).2 rfl

theorem run_cons (ℓ : Name N m) (w : List (Name N m)) (x : Form N m) : run τ (ℓ :: w) x = run τ w (step τ ℓ x) := List.foldl_cons ..

theorem run_append (w w' : List (Name N m)) (x : Form N m) : run τ (w ++ w') x = run τ w' (run τ w x) := List.foldl_append ..

theorem a_step_on_a_rest (ℓ : Name N m) (p : Fin N → Out) : step τ ℓ (rest τ p) = rest τ (doesTo τ ℓ p) := by
  cases ℓ with
  | inl r => exact an_own_step_is_one_knock τ r p
  | inr j => exact a_movers_step_moves_the_rings τ j p

theorem a_run_on_a_rest (w : List (Name N m)) (p : Fin N → Out) : run τ w (rest τ p) = rest τ (w.foldl (fun q ℓ => doesTo τ ℓ q) p) := by
  induction w generalizing p with
  | nil => rfl
  | cons ℓ w ih => rw [run_cons, a_step_on_a_rest, ih, List.foldl_cons]

theorem a_run_leaves_it_settled (w : List (Name N m)) {x : Form N m} (h : Settled τ x) : Settled τ (run τ w x) := by
  rw [(settled_is_told_by_the_outputs τ x).1 h, a_run_on_a_rest]; exact a_rest_is_settled τ _

/-- **No trace.** Two runs of steps, from any two settled forms, that leave the same outputs leave the same form, mark for mark. -/
theorem no_mark_tells_which_run_was_taken (w w' : List (Name N m)) {x x' : Form N m} (h : Settled τ x) (h' : Settled τ x')
    (e : outOf (run τ w x) = outOf (run τ w' x')) : run τ w x = run τ w' x' := by
  rw [(settled_is_told_by_the_outputs τ _).1 (a_run_leaves_it_settled τ w h), (settled_is_told_by_the_outputs τ _).1 (a_run_leaves_it_settled τ w' h'), e]

theorem own_over : ∀ p : Out, ∀ t < 13,
    (((pair true false)^[t] (ringRest p, liftRest p)).2.brings = .none ∧ (pair true false)^[13] (ringRest p, liftRest p) = (pair true false)^[12] (ringRest p, liftRest p)) ∧
    (((pair true true)^[t] (ringShut p, liftRest p)).2.brings = .none ∧ (pair true true)^[13] (ringShut p, liftRest p) = (pair true true)^[12] (ringShut p, liftRest p)) ∧
    (((pair true false)^[t] (ringPassed p, liftRest (on p))).2.brings = .none ∧
      (pair true false)^[13] (ringPassed p, liftRest (on p)) = (pair true false)^[12] (ringPassed p, liftRest (on p))) := by decide +kernel

theorem mover_over1 : ∀ p q : Out, ∀ t < 13, ((three false)^[t] (liftRest q, ringRest p, liftRest p)).2.2.brings = .none ∧
    (three false)^[13] (liftRest q, ringRest p, liftRest p) = (three false)^[12] (liftRest q, ringRest p, liftRest p) := by decide +kernel

theorem mover_over2 : ∀ p q : Out, ∀ t < 13, ((three true)^[t] (liftShut q, ringRest p, liftRest p)).2.2.brings = .none ∧
    (three true)^[13] (liftShut q, ringRest p, liftRest p) = (three true)^[12] (liftShut q, ringRest p, liftRest p) := by decide +kernel

theorem mover_over3 : ∀ q : Out, ∀ t < 13, ((three false)^[t] (liftPassed q, ringRest q, liftRest q)).2.2.brings = .none ∧
    (three false)^[13] (liftPassed q, ringRest q, liftRest q) = (three false)^[12] (liftPassed q, ringRest q, liftRest q) := by decide +kernel

theorem own_phase_over (L : Lines N m) (r₀ : Fin N) (shut pass : Bool) (p : Fin N → Out) (c : Ring) (l : Lift)
    (h1 : ∀ k, L.shut k = if k = .inl r₀ then shut else false) (h2 : ∀ k, L.pass k = if k = .inl r₀ then pass else false)
    (hb : ∀ t < 13, ((pair shut pass)^[t] (c, l)).2.brings = .none) (ho : (pair shut pass)^[13] (c, l) = (pair shut pass)^[12] (c, l)) :
    Over τ L (fun r => (if r = r₀ then c else ringRest (p r), fun j => if τ j r = r₀ then l else liftRest (p (τ j r)))) := by
  have a := own_phase τ 13 L r₀ shut pass p c l h1 h2 hb
  have b := own_phase τ 12 L r₀ shut pass p c l h1 h2 fun t ht => hb t (by omega)
  rw [ho, ← b, Function.iterate_succ_apply'] at a
  exact a

theorem mover_phase_over (L : Lines N m) (j₀ : Fin m) (pass : Bool) (z : Fin N → Lift × Ring × Lift)
    (h1 : ∀ k, L.shut k = if k = .inr j₀ then true else false) (h2 : ∀ k, L.pass k = if k = .inr j₀ then pass else false)
    (hb : ∀ t < 13, ∀ r, ((three pass)^[t] (z r)).2.2.brings = .none) (ho : ∀ r, (three pass)^[13] (z r) = (three pass)^[12] (z r)) :
    Over τ L (fun r => ((z r).2.1, fun j => if j = j₀ then (z r).1 else (z (τ j r)).2.2)) := by
  have it : ∀ {α : Type} (f : α → α) (t : ℕ) (x : α), f (f^[t] x) = f^[t + 1] x := fun f t x => (Function.iterate_succ_apply' f t x).symm
  have go : ∀ k ≤ 13, _ := fun k hk => mover_phase τ k L j₀ true pass (fun t r => ((three pass)^[t] (z r)).1) (fun t r => ((three pass)^[t] (z r)).2.1)
    (fun t r => ((three pass)^[t] (z r)).2.2) h1 h2 (fun t ht r => hb t (by omega) r) (fun t _ r => by rw [← it]; rfl) (fun t _ r => by rw [← it]; rfl)
    (fun t _ r => by rw [← it]; rfl)
  have a := go 13 le_rfl
  have b := go 12 (by decide)
  simp only [ho] at a
  rw [← b, Function.iterate_succ_apply'] at a
  exact a

/-- **Every crossing of a step has settled** when the next is made. -/
theorem each_crossing_settles (ℓ : Name N m) (p : Fin N → Out) :
    let x₁ := settle τ (shutAt ℓ) (rest τ p)
    let x₂ := settle τ (passAt ℓ) x₁
    let x₃ := settle τ (shutAt ℓ) x₂
    Over τ (shutAt ℓ) (rest τ p) ∧ Over τ (passAt ℓ) x₁ ∧ Over τ (shutAt ℓ) x₂ ∧ Over τ quiet x₃ := by
  intro x₁ x₂ x₃
  have last : Over τ quiet x₃ := by
    have : settle τ quiet x₃ = rest τ (doesTo τ ℓ p) := a_step_on_a_rest τ ℓ p
    rw [Over, this]; exact a_rest_is_settled τ _
  cases ℓ with
  | inl r₀ =>
    obtain ⟨start, e1, e2, _, _⟩ := own_stages τ r₀ p
    have hx1 : x₁ = _ := (congrArg _ start).trans e1
    have hx2 : x₂ = _ := (congrArg _ hx1).trans e2
    refine ⟨start ▸ ?_, hx1 ▸ ?_, hx2 ▸ ?_, last⟩
    · exact own_phase_over τ _ r₀ true false p _ _ (fun k => by simp [shutAt]) (fun k => by simp [shutAt]) (fun t ht => (own_over _ t ht).1.1) (own_over _ 0 (by decide)).1.2
    · exact own_phase_over τ _ r₀ true true p _ _ (fun k => by simp [passAt]) (fun k => by simp [passAt]) (fun t ht => (own_over _ t ht).2.1.1) (own_over _ 0 (by decide)).2.1.2
    · exact own_phase_over τ _ r₀ true false p _ _ (fun k => by simp [shutAt]) (fun k => by simp [shutAt]) (fun t ht => (own_over _ t ht).2.2.1) (own_over _ 0 (by decide)).2.2.2
  | inr j₀ =>
    obtain ⟨start, e1, e2, _, _⟩ := mover_stages τ j₀ p
    have hx1 : x₁ = _ := (congrArg _ start).trans e1
    have hx2 : x₂ = _ := (congrArg _ hx1).trans e2
    refine ⟨start ▸ ?_, hx1 ▸ ?_, hx2 ▸ ?_, last⟩
    · exact mover_phase_over τ _ j₀ false (fun r => (liftRest (p (τ j₀ r)), ringRest (p r), liftRest (p r))) (fun k => by simp [shutAt]) (fun k => by simp [shutAt])
        (fun t ht r => (mover_over1 _ _ t ht).1) fun r => (mover_over1 _ _ 0 (by decide)).2
    · exact mover_phase_over τ _ j₀ true (fun r => (liftShut (p (τ j₀ r)), ringRest (p r), liftRest (p r))) (fun k => by simp [passAt]) (fun k => by simp [passAt])
        (fun t ht r => (mover_over2 _ _ t ht).1) fun r => (mover_over2 _ _ 0 (by decide)).2
    · exact mover_phase_over τ _ j₀ false (fun r => (liftPassed (p (τ j₀ r)), ringRest (p (τ j₀ r)), liftRest (p (τ j₀ r)))) (fun k => by simp [shutAt]) (fun k => by simp [shutAt])
        (fun t ht r => (mover_over3 _ t ht).1) fun r => (mover_over3 _ 0 (by decide)).2

end APFSib.TheMoverDrawn
