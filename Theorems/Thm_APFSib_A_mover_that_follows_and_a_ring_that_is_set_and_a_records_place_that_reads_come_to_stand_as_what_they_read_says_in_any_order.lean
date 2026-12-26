/-
name: APFSib_A_mover_that_follows_and_a_ring_that_is_set_and_a_records_place_that_reads_come_to_stand_as_what_they_read_says_in_any_order
title: A mover that follows and a ring that is set and a records place that reads come to stand as what they read says in any order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 However they stood before, and whatever the order. The mover and the place have their own line at rest.
 Proved here: pair_follows, all19, all17, under_one, mover_quiet, mover_follows, ring_is_set, place_quiet, place_reads.
note: Sib 706, passed by Auditor 342 and 350. The limits are hers. The page is begun at rest. The list of lines is fixed and in order, and so are the stages and what each is given. In each stage every mark must be offered again after every time, and all the marks redrawn at a moment read the same page. What is not needed is a shared clock inside a stage. A mark that reads late, or another order of stages, is outside this. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_A_ring_comes_to_one_rest_in_every_order_of_its_marks_while_its_line_is_shut_and_when_it_is_opened_again
import Theorems.Thm_APFSib_While_a_rings_own_line_passes_the_knock_the_ring_and_the_two_marks_of_the_line_come_to_one_rest_in_every_order
import Theorems.Thm_APFSib_While_a_rings_own_line_stops_the_ring_and_the_two_marks_of_the_line_come_to_one_rest_in_every_order
import Theorems.Thm_APFSib_A_mover_comes_to_one_rest_in_every_order_of_its_marks_while_its_line_is_shut
import Theorems.Thm_APFSib_While_a_movers_line_passes_the_mover_and_the_two_marks_of_the_line_come_to_one_rest_in_every_order
import Theorems.Thm_APFSib_While_a_movers_line_stops_the_mover_and_the_two_marks_of_the_line_come_to_one_rest_in_every_order
import Theorems.Thm_APFSib_While_a_movers_line_stops_what_the_mover_still_brings_agrees_in_every_order_with_what_the_ring_already_has

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

/-- two marks, each a cross over the other: told which way to stand, they come to stand so -/
theorem pair_follows {α ι : Type} {mk : α → ι → Bool} {c G : ℕ → α} (h : Turns mk c G) (b nb gs gr : ι) (w : Bool)
    (hb : ∀ t, mk (G t) b = cross [mk (c t) nb, mk (c t) gr]) (hnb : ∀ t, mk (G t) nb = cross [mk (c t) b, mk (c t) gs])
    (es : ∀ᶠ t in atTop, mk (c t) gs = w) (er : ∀ᶠ t in atTop, mk (c t) gr = !w) : (∀ᶠ t in atTop, mk (c t) b = w) ∧ ∀ᶠ t in atTop, mk (c t) nb = !w := by
  cases w with
  | true =>
    have n := h.comes nb false (es.mono fun t e => by rw [hnb, e]; simp [cross])
    exact ⟨h.comes b true ((n.and er).mono fun t e => by rw [hb, e.1, e.2]; rfl), n⟩
  | false =>
    have n := h.comes b false (er.mono fun t e => by rw [hb, e]; simp [cross])
    exact ⟨n, h.comes nb true ((n.and es).mono fun t e => by rw [hnb, e.1, e.2]; rfl)⟩

theorem all19 {P : Fin 19 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (i : Fin 19) : P i := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> assumption

theorem all17 {P : Fin 17 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (i : Fin 17) : P i := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> assumption

theorem under_one {l : List Bool} (h : true ∈ l) : cross l = false := by simp [cross, h]

/-- while its line is not let by, a mover brings nothing -/
theorem mover_quiet {c : ℕ → Lift} {v : ℕ → Seen} {sh : Bool} (h : Turns liftMarks c fun t => liftStep sh false (v t) (c t)) (n0 : (c 0).np = true) (b0 : (c 0).brings = .none) : ∀ t, (c t).np = true ∧ (c t).brings = .none := by
  have np : ∀ t, (c t).np = true := h.stays 12 true n0 fun t _ => rfl
  simp only [Lift.brings, Force.none, Force.mk.injEq] at b0
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b0
  have n1 : ∀ t, (c t).Sa = false := h.stays 13 false b1 fun t _ => under_one (l := [(c t).np, (c t).nba]) (by rw [np t]; exact List.mem_cons_self)
  have n2 : ∀ t, (c t).Ra = false := h.stays 14 false b2 fun t _ => under_one (l := [(c t).np, (c t).ba]) (by rw [np t]; exact List.mem_cons_self)
  have n3 : ∀ t, (c t).S3 = false := h.stays 15 false b3 fun t _ => under_one (l := [(c t).np, (c t).nb3]) (by rw [np t]; exact List.mem_cons_self)
  have n4 : ∀ t, (c t).R3 = false := h.stays 16 false b4 fun t _ => under_one (l := [(c t).np, (c t).b3]) (by rw [np t]; exact List.mem_cons_self)
  have n5 : ∀ t, (c t).S7 = false := h.stays 17 false b5 fun t _ => under_one (l := [(c t).np, (c t).nb7]) (by rw [np t]; exact List.mem_cons_self)
  have n6 : ∀ t, (c t).R7 = false := h.stays 18 false b6 fun t _ => under_one (l := [(c t).np, (c t).b7]) (by rw [np t]; exact List.mem_cons_self)
  exact fun t => ⟨np t, by simp only [Lift.brings, Force.none, Force.mk.injEq]; exact ⟨n1 t, n2 t, n3 t, n4 t, n5 t, n6 t⟩⟩

/-- **a mover at rest comes to stand as the ring that it follows** -/
theorem mover_follows {c : ℕ → Lift} {v : ℕ → Seen} (h : Turns liftMarks c fun t => liftStep false false (v t) (c t)) (q : Out) (n0 : (c 0).np = true) (b0 : (c 0).brings = .none)
    (e : ∀ᶠ t in atTop, v t = (ringRest q).seen) : ∀ᶠ t in atTop, c t = liftRest q := by
  have np := fun t => (mover_quiet h n0 b0 t).1
  have no : ∀ t, (c t).Sa = false ∧ (c t).Ra = false ∧ (c t).S3 = false ∧ (c t).R3 = false ∧ (c t).S7 = false ∧ (c t).R7 = false := fun t => by
    have := (mover_quiet h n0 b0 t).2; simpa only [Lift.brings, Force.none, Force.mk.injEq] using this
  have two : ∀ x : Bool, cross [false, x] = !x := by decide
  have g0 : ∀ᶠ t in atTop, liftMarks (c t) 0 = (q.1 == q.2) := h.comes 0 _ (e.mono fun t e => by show cross [false, (v t).na] = _; rw [e, two]; exact Bool.not_not _)
  have g1 : ∀ᶠ t in atTop, liftMarks (c t) 1 = !(q.1 == q.2) := h.comes 1 _ (e.mono fun t e => by show cross [false, (v t).a] = _; rw [e, two]; rfl)
  have g4 : ∀ᶠ t in atTop, liftMarks (c t) 4 = q.1 := h.comes 4 _ (e.mono fun t e => by show cross [false, (v t).s2] = _; rw [e, two]; exact Bool.not_not _)
  have g5 : ∀ᶠ t in atTop, liftMarks (c t) 5 = !q.1 := h.comes 5 _ (e.mono fun t e => by show cross [false, (v t).s3] = _; rw [e, two]; rfl)
  have g8 : ∀ᶠ t in atTop, liftMarks (c t) 8 = q.2 := h.comes 8 _ (e.mono fun t e => by show cross [false, (v t).s6] = _; rw [e, two]; exact Bool.not_not _)
  have g9 : ∀ᶠ t in atTop, liftMarks (c t) 9 = !q.2 := h.comes 9 _ (e.mono fun t e => by show cross [false, (v t).s7] = _; rw [e, two]; rfl)
  obtain ⟨a1, a2⟩ := pair_follows h 2 3 0 1 (q.1 == q.2) (fun _ => rfl) (fun _ => rfl) g0 g1
  obtain ⟨a3, a4⟩ := pair_follows h 6 7 4 5 q.1 (fun _ => rfl) (fun _ => rfl) g4 g5
  obtain ⟨a5, a6⟩ := pair_follows h 10 11 8 9 q.2 (fun _ => rfl) (fun _ => rfl) g8 g9
  have all : ∀ i : Fin 19, ∀ᶠ t in atTop, liftMarks (c t) i = liftMarks (liftRest q) i :=
    all19 (P := fun i => ∀ᶠ t in atTop, liftMarks (c t) i = liftMarks (liftRest q) i)
      g0 g1 a1 a2 g4 g5 a3 a4 g8 g9 a5 a6 (.of_forall np) (.of_forall fun t => (no t).1) (.of_forall fun t => (no t).2.1) (.of_forall fun t => (no t).2.2.1) (.of_forall fun t => (no t).2.2.2.1) (.of_forall fun t => (no t).2.2.2.2.1) (.of_forall fun t => (no t).2.2.2.2.2)
  exact (eventually_all.2 all).mono fun t ht => lift_told _ _ ht

/-- **a ring that a mover sets comes to stand as it is set,** from any state at all -/
theorem ring_is_set {c : ℕ → Ring} {f : ℕ → Force} (h : Turns ringMarks c fun t => ringStep false false (f t) (c t)) (q : Out) (e : ∀ᶠ t in atTop, f t = (liftPassed q).brings) :
    ∀ᶠ t in atTop, c t = ringRest q := by
  have nk : ∀ᶠ t in atTop, (c t).nk = true := h.comes 14 true (.of_forall fun t => rfl)
  have SA : ∀ᶠ t in atTop, (c t).SA = false := h.comes 15 false (nk.mono fun t e => under_one (l := [(c t).nk, (c t).nq]) (by rw [e]; exact List.mem_cons_self))
  have RA : ∀ᶠ t in atTop, (c t).RA = false := h.comes 16 false (nk.mono fun t e => under_one (l := [(c t).nk, (c t).q]) (by rw [e]; exact List.mem_cons_self))
  have fq : (liftPassed q).brings = ⟨q.1 == q.2, !(q.1 == q.2), q.1, !q.1, q.2, !q.2⟩ := (show ∀ q : Out, (liftPassed q).brings = ⟨q.1 == q.2, !(q.1 == q.2), q.1, !q.1, q.2, !q.2⟩ by decide +kernel) q
  rw [fq] at e
  obtain ⟨q1, q2⟩ := q
  have go : ∀ (i : Fin 17) (w : Bool) (P : ℕ → Prop), (∀ᶠ t in atTop, P t) → (∀ t, P t → f t = ⟨q1 == q2, !(q1 == q2), q1, !q1, q2, !q2⟩ → (c t).SA = false → (c t).RA = false → ringMarks (ringStep false false (f t) (c t)) i = w) →
      ∀ᶠ t in atTop, ringMarks (c t) i = w := fun i w P hP k => h.comes i w ((hP.and (e.and (SA.and RA))).mono fun t a => k t a.1 a.2.1 a.2.2.1 a.2.2.2)
  have two : ∀ x : Bool, cross [false, x] = !x := by decide
  -- the marks of a ring, each by its own cross
  have gs0 := go 0; have gs1 := go 1; have gs2 := go 2; have gs3 := go 3; have gs4 := go 4; have gs5 := go 5; have gs6 := go 6; have gs7 := go 7
  have ga := go 8; have gna := go 9
  have R : ∀ t, f t = ⟨q1 == q2, !(q1 == q2), q1, !q1, q2, !q2⟩ → (c t).SA = false → (c t).RA = false →
      ringMarks (ringStep false false (f t) (c t)) 2 = cross [(c t).s0, (c t).s3, q1] ∧ ringMarks (ringStep false false (f t) (c t)) 3 = cross [(c t).s2, (c t).s4, !q1] ∧
      ringMarks (ringStep false false (f t) (c t)) 6 = cross [(c t).s1, (c t).s7, q2] ∧ ringMarks (ringStep false false (f t) (c t)) 7 = cross [(c t).s6, (c t).s5, !q2] ∧
      ringMarks (ringStep false false (f t) (c t)) 8 = cross [(c t).na, false, !(q1 == q2)] ∧ ringMarks (ringStep false false (f t) (c t)) 9 = cross [(c t).a, false, q1 == q2] := fun t e s r => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show cross [(c t).s0, (c t).s3, (f t).S3] = _; rw [e]
    · show cross [(c t).s2, (c t).s4, (f t).R3] = _; rw [e]
    · show cross [(c t).s1, (c t).s7, (f t).S7] = _; rw [e]
    · show cross [(c t).s6, (c t).s5, (f t).R7] = _; rw [e]
    · show cross [(c t).na, (c t).RA, (f t).Ra] = _; rw [e, r]
    · show cross [(c t).a, (c t).SA, (f t).Sa] = _; rw [e, s]
  have T : ∀ᶠ _t : ℕ in atTop, True := .of_forall fun _ => trivial
  have side : (∀ᶠ t in atTop, (c t).a = (q1 == q2)) ∧ ∀ᶠ t in atTop, (c t).na = !(q1 == q2) := by
    cases hq : (q1 == q2) <;> rw [hq] at R
    · have a : ∀ᶠ t in atTop, (c t).a = false := ga false _ T fun t _ e s r => by rw [(R t (by rw [e, hq]) s r).2.2.2.2.1]; exact under_one (by simp)
      exact ⟨a, gna true _ a fun t a e s r => by rw [(R t (by rw [e, hq]) s r).2.2.2.2.2, a]; rfl⟩
    · have a : ∀ᶠ t in atTop, (c t).na = false := gna false _ T fun t _ e s r => by rw [(R t (by rw [e, hq]) s r).2.2.2.2.2]; exact under_one (by simp)
      exact ⟨ga true _ a fun t a e s r => by rw [(R t (by rw [e, hq]) s r).2.2.2.2.1, a]; rfl, a⟩
  obtain ⟨sa, sna⟩ := side
  have ks : ∀ᶠ t in atTop, (c t).ks = !(q1 == q2) := h.comes 10 _ (sa.mono fun t a => by show cross [false, (c t).a] = _; rw [a, two])
  have kr : ∀ᶠ t in atTop, (c t).kr = !!(q1 == q2) := h.comes 11 _ (sna.mono fun t a => by show cross [false, (c t).na] = _; rw [a, two])
  obtain ⟨q', nq'⟩ := pair_follows h 12 13 10 11 (!(q1 == q2)) (fun _ => rfl) (fun _ => rfl) ks kr
  -- the eight marks
  have eight : (∀ᶠ t in atTop, (c t).s0 = (ringRest (q1, q2)).s0) ∧ (∀ᶠ t in atTop, (c t).s1 = (ringRest (q1, q2)).s1) ∧ (∀ᶠ t in atTop, (c t).s2 = (ringRest (q1, q2)).s2) ∧ (∀ᶠ t in atTop, (c t).s3 = (ringRest (q1, q2)).s3) ∧
      (∀ᶠ t in atTop, (c t).s4 = (ringRest (q1, q2)).s4) ∧ (∀ᶠ t in atTop, (c t).s5 = (ringRest (q1, q2)).s5) ∧ (∀ᶠ t in atTop, (c t).s6 = (ringRest (q1, q2)).s6) ∧ ∀ᶠ t in atTop, (c t).s7 = (ringRest (q1, q2)).s7 := by
    have r0 : ∀ (x y : Bool), (∀ᶠ t in atTop, (c t).a = x) → (∀ᶠ t in atTop, (c t).s7 = y) → ∀ᶠ t in atTop, (c t).s0 = cross [x, y] := fun x y a b => h.comes 0 _ ((a.and b).mono fun t e => by show cross [(c t).a, (c t).s7] = _; rw [e.1, e.2])
    have r4 : ∀ (x y : Bool), (∀ᶠ t in atTop, (c t).a = x) → (∀ᶠ t in atTop, (c t).s6 = y) → ∀ᶠ t in atTop, (c t).s4 = cross [x, y] := fun x y a b => h.comes 4 _ ((a.and b).mono fun t e => by show cross [(c t).a, (c t).s6] = _; rw [e.1, e.2])
    have r1 : ∀ (x y : Bool), (∀ᶠ t in atTop, (c t).s0 = x) → (∀ᶠ t in atTop, (c t).s2 = y) → ∀ᶠ t in atTop, (c t).s1 = cross [x, y] := fun x y a b => h.comes 1 _ ((a.and b).mono fun t e => by show cross [(c t).s0, (c t).s2] = _; rw [e.1, e.2])
    have r5 : ∀ (x y : Bool), (∀ᶠ t in atTop, (c t).s4 = x) → (∀ᶠ t in atTop, (c t).s3 = y) → ∀ᶠ t in atTop, (c t).s5 = cross [x, y] := fun x y a b => h.comes 5 _ ((a.and b).mono fun t e => by show cross [(c t).s4, (c t).s3] = _; rw [e.1, e.2])
    have r1' : (∀ᶠ t in atTop, (c t).s0 = true) → ∀ᶠ t in atTop, (c t).s1 = false := fun a => h.comes 1 _ (a.mono fun t e => by show cross [(c t).s0, (c t).s2] = _; rw [e]; exact under_one (by simp))
    have r5' : (∀ᶠ t in atTop, (c t).s4 = true) → ∀ᶠ t in atTop, (c t).s5 = false := fun a => h.comes 5 _ (a.mono fun t e => by show cross [(c t).s4, (c t).s3] = _; rw [e]; exact under_one (by simp))
    have r0' : (∀ᶠ t in atTop, (c t).a = true) → ∀ᶠ t in atTop, (c t).s0 = false := fun a => h.comes 0 _ (a.mono fun t e => by show cross [(c t).a, (c t).s7] = _; rw [e]; exact under_one (by simp))
    have r4' : (∀ᶠ t in atTop, (c t).a = true) → ∀ᶠ t in atTop, (c t).s4 = false := fun a => h.comes 4 _ (a.mono fun t e => by show cross [(c t).a, (c t).s6] = _; rw [e]; exact under_one (by simp))
    cases q1 <;> cases q2
    · have s3 : ∀ᶠ t in atTop, (c t).s3 = false := gs3 _ _ T fun t _ e s r => by rw [(R t e s r).2.1]; exact under_one (by simp)
      have s7 : ∀ᶠ t in atTop, (c t).s7 = false := gs7 _ _ T fun t _ e s r => by rw [(R t e s r).2.2.2.1]; exact under_one (by simp)
      have s0 := r0' sa; have s4 := r4' sa
      have s2 : ∀ᶠ t in atTop, (c t).s2 = true := gs2 _ _ (s0.and s3) fun t a e s r => by rw [(R t e s r).1, a.1, a.2]; rfl
      have s1 := r1 _ _ s0 s2
      have s6 : ∀ᶠ t in atTop, (c t).s6 = true := gs6 _ _ (s1.and s7) fun t a e s r => by rw [(R t e s r).2.2.1, a.1, a.2]; rfl
      exact ⟨s0, s1, s2, s3, s4, r5 _ _ s4 s3, s6, s7⟩
    · have s3 : ∀ᶠ t in atTop, (c t).s3 = false := gs3 _ _ T fun t _ e s r => by rw [(R t e s r).2.1]; exact under_one (by simp)
      have s6 : ∀ᶠ t in atTop, (c t).s6 = false := gs6 _ _ T fun t _ e s r => by rw [(R t e s r).2.2.1]; exact under_one (by simp)
      have s4 := r4 _ _ sa s6
      have s5 := r5' s4
      have s7 : ∀ᶠ t in atTop, (c t).s7 = true := gs7 _ _ (s6.and s5) fun t a e s r => by rw [(R t e s r).2.2.2.1, a.1, a.2]; rfl
      have s0 := r0 _ _ sa s7
      have s2 : ∀ᶠ t in atTop, (c t).s2 = true := gs2 _ _ (s0.and s3) fun t a e s r => by rw [(R t e s r).1, a.1, a.2]; rfl
      exact ⟨s0, r1 _ _ s0 s2, s2, s3, s4, s5, s6, s7⟩
    · have s2 : ∀ᶠ t in atTop, (c t).s2 = false := gs2 _ _ T fun t _ e s r => by rw [(R t e s r).1]; exact under_one (by simp)
      have s7 : ∀ᶠ t in atTop, (c t).s7 = false := gs7 _ _ T fun t _ e s r => by rw [(R t e s r).2.2.2.1]; exact under_one (by simp)
      have s0 := r0 _ _ sa s7
      have s1 := r1' s0
      have s6 : ∀ᶠ t in atTop, (c t).s6 = true := gs6 _ _ (s1.and s7) fun t a e s r => by rw [(R t e s r).2.2.1, a.1, a.2]; rfl
      have s4 := r4 _ _ sa s6
      have s3 : ∀ᶠ t in atTop, (c t).s3 = true := gs3 _ _ (s2.and s4) fun t a e s r => by rw [(R t e s r).2.1, a.1, a.2]; rfl
      exact ⟨s0, s1, s2, s3, s4, r5 _ _ s4 s3, s6, s7⟩
    · have s2 : ∀ᶠ t in atTop, (c t).s2 = false := gs2 _ _ T fun t _ e s r => by rw [(R t e s r).1]; exact under_one (by simp)
      have s6 : ∀ᶠ t in atTop, (c t).s6 = false := gs6 _ _ T fun t _ e s r => by rw [(R t e s r).2.2.1]; exact under_one (by simp)
      have s0 := r0' sa; have s4 := r4' sa
      have s3 : ∀ᶠ t in atTop, (c t).s3 = true := gs3 _ _ (s2.and s4) fun t a e s r => by rw [(R t e s r).2.1, a.1, a.2]; rfl
      have s5 := r5 _ _ s4 s3
      have s7 : ∀ᶠ t in atTop, (c t).s7 = true := gs7 _ _ (s6.and s5) fun t a e s r => by rw [(R t e s r).2.2.2.1, a.1, a.2]; rfl
      exact ⟨s0, r1 _ _ s0 s2, s2, s3, s4, s5, s6, s7⟩
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := eight
  have kr' : ∀ᶠ t in atTop, (c t).kr = (q1 == q2) := kr.mono fun t e => e.trans (Bool.not_not _)
  have nq'' : ∀ᶠ t in atTop, (c t).nq = (q1 == q2) := nq'.mono fun t e => e.trans (Bool.not_not _)
  have all : ∀ i : Fin 17, ∀ᶠ t in atTop, ringMarks (c t) i = ringMarks (ringRest (q1, q2)) i :=
    all17 (P := fun i => ∀ᶠ t in atTop, ringMarks (c t) i = ringMarks (ringRest (q1, q2)) i) s0 s1 s2 s3 s4 s5 s6 s7 sa sna ks kr' q' nq'' nk SA RA
  exact (eventually_all.2 all).mono fun t ht => ring_told _ _ ht

/-- with its line at rest a record stands as it did -/
theorem place_quiet {c : ℕ → Cell} {v w : ℕ → Seen} (b κ : Bool) (h : Turns cellMarks c fun t => cellStep b false (v t) (w t) (c t)) (h0 : Quiet κ (c 0)) : ∀ t, Quiet κ (c t) := by
  have nd : ∀ t, (c t).nd = true := h.stays 5 true h0.1 fun t _ => rfl
  have g : ∀ t, (c t).g = false := h.stays 6 false h0.2.1 fun t _ => by show cross [(c t).nd, _] = false; rw [nd t]; simp [cross]
  have kk : ∀ t, (c t).nk = !κ ∧ (c t).k = κ := by
    obtain ⟨u, -, s⟩ := h
    intro t
    induction t with
    | zero => exact h0.2.2
    | succ t ih =>
      have a := s t 7; have b := s t 8
      constructor
      · refine a.trans ?_
        show (if _ then cross [(c t).k, (c t).g] else (c t).nk) = _
        rw [ih.2, ih.1, g t]; split <;> cases κ <;> rfl
      · refine b.trans ?_
        show (if _ then cross [(c t).nk] else (c t).k) = _
        rw [ih.2, ih.1]; split <;> cases κ <;> rfl
  exact fun t => ⟨nd t, g t, (kk t).1, (kk t).2⟩

/-- **a record's place, with its line at rest, comes to read what stands** -/
theorem place_reads {c : ℕ → Cell} {v w : ℕ → Seen} (b κ : Bool) (h : Turns cellMarks c fun t => cellStep b false (v t) (w t) (c t)) (p q : Out) (h0 : Quiet κ (c 0))
    (ev : ∀ᶠ t in atTop, v t = (ringRest p).seen) (ew : ∀ᶠ t in atTop, w t = (ringRest q).seen) : ∀ᶠ t in atTop, c t = cellRest b κ p q := by
  have qt := place_quiet b κ h h0
  have table : ∀ (b κ : Bool) (p q : Out), let r := cellRest b κ p q; let x := cellStep b false (ringRest p).seen (ringRest q).seen r; x.c0 = r.c0 ∧ x.c1 = r.c1 ∧ x.c2 = r.c2 ∧ x.c3 = r.c3 ∧ cross [r.c0, r.c1, r.c2, r.c3] = r.nt := by decide +kernel
  obtain ⟨t0, t1, t2, t3, t4⟩ := table b κ p q
  have ee := ev.and ew
  have c0 : ∀ᶠ t in atTop, cellMarks (c t) 0 = (cellRest b κ p q).c0 := h.comes 0 _ (ee.mono fun t e => by show cross [(w t).s3, (w t).s7, if b then (v t).s6 else (v t).s2] = _; rw [e.1, e.2]; exact t0)
  have c1 : ∀ᶠ t in atTop, cellMarks (c t) 1 = (cellRest b κ p q).c1 := h.comes 1 _ (ee.mono fun t e => by show cross [(w t).s2, (w t).s7, if b then (v t).s3 else (v t).s6] = _; rw [e.1, e.2]; exact t1)
  have c2 : ∀ᶠ t in atTop, cellMarks (c t) 2 = (cellRest b κ p q).c2 := h.comes 2 _ (ee.mono fun t e => by show cross [(w t).s2, (w t).s6, if b then (v t).s7 else (v t).s3] = _; rw [e.1, e.2]; exact t2)
  have c3 : ∀ᶠ t in atTop, cellMarks (c t) 3 = (cellRest b κ p q).c3 := h.comes 3 _ (ee.mono fun t e => by show cross [(w t).s3, (w t).s6, if b then (v t).s2 else (v t).s7] = _; rw [e.1, e.2]; exact t3)
  have nt : ∀ᶠ t in atTop, cellMarks (c t) 4 = (cellRest b κ p q).nt := h.comes 4 _ (((c0.and c1).and (c2.and c3)).mono fun t e => by
    obtain ⟨⟨e0, e1⟩, e2, e3⟩ := e
    show cross [cellMarks (c t) 0, cellMarks (c t) 1, cellMarks (c t) 2, cellMarks (c t) 3] = _
    rw [e0, e1, e2, e3]; exact t4)
  have all : ∀ i : Fin 9, ∀ᶠ t in atTop, cellMarks (c t) i = cellMarks (cellRest b κ p q) i := fun i => by
    match i with
    | 0 => exact c0 | 1 => exact c1 | 2 => exact c2 | 3 => exact c3 | 4 => exact nt
    | 5 => exact .of_forall fun t => (qt t).1 | 6 => exact .of_forall fun t => (qt t).2.1 | 7 => exact .of_forall fun t => (qt t).2.2.1 | 8 => exact .of_forall fun t => (qt t).2.2.2
  exact (eventually_all.2 all).mono fun t ht => cell_told _ _ ht

end APFSib.AnyOrder
