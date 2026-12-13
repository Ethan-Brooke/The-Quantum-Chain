/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_the_raw_forms_arithmetic_is_a_grid_a_place_read_as_the_oriented_multiplicity_drawn_a_hop_drawing_one_mark_forward_or_its_twin_back_meets_both_laws_and_record_108
title: The raw form's arithmetic is a grid: a place read as the oriented multiplicity drawn, a hop drawing one mark
 forward or its twin back, meets both laws and record 108
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 22:13 ("Proceed"): test candidate definitions of the grid's hop. A direction,
 not a ruling. Used: the master's omult, once, runDrawing and hopBack (row 517); this packet's sixth file
 (forward_count_cons and statement 9, the grid's end from the two laws and record 108).
status: PROVED (standard axioms at most). No definitions.
statement: in words. Marks with a twin; d axes, each a mark, no two the same and none another's twin or its own.
 A hop forward along an axis draws its mark beside what is drawn; a hop back draws its twin. A place is read as the
 oriented multiplicity of what is drawn.
 1. The oriented multiplicity of what a run draws is the start's, moved by one mark's oriented multiplicity forward
    or back at each hop.
 2. On oriented multiplicities each hop back undoes its hop, and any two hops commute.
 3. Read at an axis's mark, the oriented multiplicity reached is the start's plus the run's count on that axis; so
    no run with a count other than nought comes back (record 108's condition).
 4. So the oriented multiplicities runs reach are the grid of d axes, the start at nought: no call, no record
    premise.
note: What it shows. A candidate definition of the grid's hop, tested: if a place is read as the raw form of what
 has been drawn and a hop draws one mark (its twin for the hop back), the grid's two laws and record 108 are theorems
 of the raw form's own arithmetic (marks counted, a mark beside its twin nothing). This is the author's reading of
 21:19 (the two laws are Laws of Form's crossing and unordered space with calling set aside) made into a grid. Against
 the eighth file's candidate (a hop as crossing a link acting as its number), this one meets law 1 with no mirror and
 record 108 with no J3. Its content is row 370's sentence (a place is told apart only by the oriented count of the
 hops to it, the builder's of 4 December), in the raw form's words; record 107 says the grid is to be derived, not
 ruled, so this is a test of a reading, not a candidate for a ruling (amended 22:31). Not shown: that the occupant's
 grid places are raw forms or its hops draw marks. No count change is claimed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_runs_a_run_after_a_run_is_a_run_so_the_sentence_at_runs_gives_D_OM_on_runs_and_D_OM_on_runs_is_exactly_hops_commuting_and_the_hop_back_undoing_the_hop

set_option autoImplicit false

namespace APFSib.MobiusOccupant.TheRawFormIsAGrid

open APFOriented APFSib.MobiusOccupant.GridRuns

variable {X : Type*} [DecidableEq X] {d : ℕ}

omit [DecidableEq X] in
/-- Oriented multiplicities add. -/
theorem omult_add (tw : X → X) (c c' : Drawing X) : omult tw (c + c') = omult tw c + omult tw c' := by
  funext x; simp only [omult, Pi.add_apply]; ring

/-- 1. **A run's drawing, read by its oriented multiplicity, moves by one mark's oriented multiplicity a hop.**
Drawing a run's marks beside a start (forward, the axis's mark; back, its twin), the oriented multiplicity of what
is drawn is the start's, moved one mark's oriented multiplicity forward or back at each hop. -/
theorem the_oriented_multiplicity_of_what_a_run_draws (tw : X → X) (htw : ∀ x, tw (tw x) = x)
    (ax : Fin d → X) (c₀ : Drawing X) (w : List (Fin d × Bool)) :
    omult tw (w.foldr (fun h c => c + once (if h.2 then ax h.1 else tw (ax h.1))) c₀) =
      w.foldr (fun h m => if h.2 then m + omult tw (once (ax h.1)) else m - omult tw (once (ax h.1)))
        (omult tw c₀) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [List.foldr_cons]
    rw [omult_add, ih]
    obtain ⟨i, s⟩ := h
    cases s
    · simp only [Bool.false_eq_true, if_false]
      have : omult tw (once (tw (ax i))) = -omult tw (once (ax i)) := by
        funext y
        have e1 : (y = tw (ax i)) ↔ (tw y = ax i) := ⟨fun e => by rw [e, htw], fun e => by rw [← e, htw]⟩
        have e2 : (tw y = tw (ax i)) ↔ (y = ax i) := ⟨fun e => by rw [← htw y, e, htw], fun e => by rw [e]⟩
        simp only [omult, once, Pi.neg_apply, e1, e2]
        ring
      rw [this, sub_eq_add_neg]
    · simp only [if_true]

/-- 2. **The two laws hold.** On the oriented multiplicities, a hop back undoes its hop and any two hops commute. -/
theorem on_oriented_multiplicities_the_hop_back_undoes_the_hop_and_hops_commute (tw : X → X) (ax : Fin d → X) :
    (∀ (h : Fin d × Bool) (m : Drawing X),
      (fun (g : Fin d × Bool) (m : Drawing X) => if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1)))
        (hopBack h)
        ((fun (g : Fin d × Bool) (m : Drawing X) => if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1)))
          h m) = m) ∧
      ∀ (a b : Fin d × Bool) (m : Drawing X),
        (fun (g : Fin d × Bool) (m : Drawing X) => if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1)))
          a ((fun (g : Fin d × Bool) (m : Drawing X) =>
            if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) b m) =
        (fun (g : Fin d × Bool) (m : Drawing X) => if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1)))
          b ((fun (g : Fin d × Bool) (m : Drawing X) =>
            if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) a m) := by
  refine ⟨fun h m => ?_, fun a b m => ?_⟩
  · obtain ⟨i, s⟩ := h; cases s <;> simp [hopBack]
  · obtain ⟨i, s⟩ := a; obtain ⟨j, t⟩ := b
    cases s <;> cases t <;> simp only [Bool.false_eq_true, if_false, if_true] <;> abel

/-- 3. **Record 108 holds.** Where the axes' marks are distinct and none is another's twin (nor its own), the
oriented multiplicity reached, read at an axis's mark, is the start's plus the run's count on that axis. So no run
with a count other than nought comes back. -/
theorem on_oriented_multiplicities_no_run_with_a_count_comes_back (tw : X → X) (ax : Fin d → X)
    (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j) (m₀ : Drawing X) (w : List (Fin d × Bool)) :
    (∀ j, (w.foldr (fun (g : Fin d × Bool) (m : Drawing X) =>
        if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) m₀) (ax j) =
      m₀ (ax j) + omult hopBack (runDrawing w) (j, true)) ∧
    (w.foldr (fun (g : Fin d × Bool) (m : Drawing X) =>
        if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) m₀ = m₀ →
      (fun i => omult hopBack (runDrawing w) (i, true)) = 0) := by
  have hu : ∀ i j, omult tw (once (ax i)) (ax j) = if i = j then 1 else 0 := by
    intro i j
    simp only [omult, once]
    rw [if_neg (hnt j i), sub_zero]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun e => hij (hinj e).symm), if_neg hij]
  have key : ∀ j, (w.foldr (fun (g : Fin d × Bool) (m : Drawing X) =>
        if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) m₀) (ax j) =
      m₀ (ax j) + omult hopBack (runDrawing w) (j, true) := by
    intro j
    induction w with
    | nil => simp [omult, runDrawing]
    | cons g w ih =>
      have hc := congrFun (forward_count_cons g w) j
      simp only [List.foldr_cons]
      rw [hc]
      obtain ⟨i, s⟩ := g
      cases s
      · simp only [Bool.false_eq_true, if_false, Pi.sub_apply, ih, hu, Pi.add_apply, Pi.neg_apply,
          Pi.single_apply]
        by_cases hij : j = i
        · subst hij; simp; ring
        · simp [hij, Ne.symm hij]
      · simp only [if_true, Pi.add_apply, ih, hu, Pi.single_apply]
        by_cases hij : j = i
        · subst hij; simp; ring
        · simp [hij, Ne.symm hij]
  refine ⟨key, fun hback => ?_⟩
  funext j
  have := key j
  rw [hback] at this
  simpa using this.symm

/-- 4. **So the oriented multiplicities a run can draw are the grid**: from any start, the oriented multiplicities
reached by runs of hops (forward drawing an axis's mark, back drawing its twin) are, with their hops, the grid of
`d` axes, the start at nought. No call, no record premise. -/
theorem the_oriented_multiplicities_runs_reach_are_the_grid (tw : X → X) (ax : Fin d → X)
    (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j) (m₀ : Drawing X) :
    ∃ e : {p : Drawing X // ∃ w : List (Fin d × Bool), w.foldr (fun (g : Fin d × Bool) (m : Drawing X) =>
        if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) m₀ = p} ≃ (Fin d → ℤ),
      e ⟨m₀, [], rfl⟩ = 0 := by
  obtain ⟨e, he0, -, -⟩ := the_grids_end_from_the_hop_back_undoing_the_hop_and_hops_commuting
    (fun (g : Fin d × Bool) (m : Drawing X) => if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1)))
    m₀ (fun w => w.foldr (fun (g : Fin d × Bool) (m : Drawing X) =>
        if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) m₀)
    (fun w i => omult hopBack (runDrawing w) (i, true)) rfl (fun _ _ => rfl)
    (by funext i; simp [omult, runDrawing]) (fun h w => forward_count_cons h w)
    (fun h w => (on_oriented_multiplicities_the_hop_back_undoes_the_hop_and_hops_commute tw ax).1 h _)
    (fun i j w => (on_oriented_multiplicities_the_hop_back_undoes_the_hop_and_hops_commute tw ax).2 (i, true) (j, true) _)
    (fun w hw => (on_oriented_multiplicities_no_run_with_a_count_comes_back tw ax hinj hnt m₀ w).2 hw)
  exact ⟨e, he0⟩

end APFSib.MobiusOccupant.TheRawFormIsAGrid
