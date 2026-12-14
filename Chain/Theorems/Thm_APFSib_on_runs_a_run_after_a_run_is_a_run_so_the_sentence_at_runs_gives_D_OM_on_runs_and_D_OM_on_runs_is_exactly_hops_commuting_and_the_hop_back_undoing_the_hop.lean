/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_on_runs_a_run_after_a_run_is_a_run_so_the_sentence_at_runs_gives_D_OM_on_runs_and_D_OM_on_runs_is_exactly_hops_commuting_and_the_hop_back_undoing_the_hop
title: On runs: a run after a run is a run, so the sentence at runs gives D-OM on runs; and D-OM on runs is exactly
 hops commuting with the hop back undoing the hop
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 21:07 ("Yes"), to Sib's question of 21:03 whether to start on the grid end on
 runs of hops. A direction, not a ruling. At the grid's end (row 529, record 140's route 7) call 7 grounds hB01, that
 places every record reads alike are one, beside hOM, the sentence at runs (a record reads a run of hops only
 through its oriented multiplicity). Used: row 529's the_places_the_runs_reach_are_the_grid and the master's omult,
 runDrawing and hopBack (row 517); Mathlib's noncommPiCoprod and zpowersHom.
status: PROVED (standard axioms at most). No definitions.
statement: in words. Places P; a hop for each axis and direction; reach w the place a run w from the start reaches,
 with reach (h :: w) = hop h (reach w). A run's oriented multiplicity is that of its drawing under the hop back.
 1. A run after a run is a run: the run v from the place w reaches reaches the place v ++ w reaches.
 2. The oriented multiplicity of a joined run is the sum of the two.
 3. So where every record at a place reads the run from the start only through its oriented multiplicity (the
    sentence at runs), two runs of one oriented multiplicity reach places that every record reads alike after every
    further run of hops: D-OM on runs, along runs of hops, with no call 7.
 4. Row 529's end holds with call 7 weakened to: places every record reads alike after every run of hops are one.
 5. Call 7 at the places gives 4's premise, so 4 asks less than row 529.
 6. If runs of one oriented multiplicity reach one place, then at every reached place each hop back undoes its hop
    and any two hops commute.
 7. Conversely, if at every reached place each hop back undoes its hop and any two forward hops commute, runs of
    one oriented multiplicity reach one place. The reached places carry an action of the whole-number grid: each
    forward hop is a permutation of them with the hop back its reverse, and they commute.
 8. So D-OM on runs, said of places, is exactly those two local laws.
 9. With the two laws and record 108's condition, the places the runs reach are the grid of d axes, with no call 7
    and no sentence at runs (row 529 with the records taken as the places themselves; ruling A is idle).
 10. Control: where each run is its own place, two runs of one oriented multiplicity reach two places; the laws are
    not free.
note: What it shows. At the families' ends a step had to be shown to act on numbers (the fourth and fifth packets).
 At the grid that comes free: a hop adds its unit to the run's oriented multiplicity, because a run after a run is a
 run (1, 2). So the sentence at runs gives D-OM along runs of hops (3), and call 7 at the grid can be weakened (4, 5).
 Said of places, D-OM on runs is exactly two local laws: the hop back undoes the hop, and hops commute (8); with
 record 108 they give the grid alone (9). Not shown: the two laws on the occupant. On the original occupant (row
 540) D-OM on runs is read over every in-budget word, not only runs of hops, so 3 does not reduce it there; 8 is
 general and, read at row 540's places (B01 classes, with the hop hwell makes well defined), would say row 540's
 premise is exactly the two laws on B01 classes, but that tie is not typed here. That the hop back undoing the hop
 is the step behind W (the hop back is the walk back), and that commuting is the axes' independence, are readings,
 not shown. No count change is claimed. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOriented_the_grids_end_said_of_the_places_the_runs_reach_so_no_call_says_every_place_is_reached_route_7_as_ruled
import Mathlib.GroupTheory.NoncommPiCoprod

set_option autoImplicit false

namespace APFSib.MobiusOccupant.GridRuns

open APFOriented

variable {P : Type*} {d : ℕ}

/-- A run's oriented multiplicity, read at the forward hop of an axis. -/
theorem omult_runDrawing_cons (h : Fin d × Bool) (w : List (Fin d × Bool)) (x : Fin d × Bool) :
    omult hopBack (runDrawing (h :: w)) x =
      ((if h = x then 1 else 0) - (if h = hopBack x then 1 else 0)) + omult hopBack (runDrawing w) x := by
  simp only [omult, runDrawing, List.count_cons, beq_iff_eq]
  push_cast
  split_ifs <;> ring

/-- 1. **A run after a run is a run.** The place reached by the run `v` from the place a run `w` reaches is the
place the joined run `v ++ w` reaches. -/
theorem a_run_after_a_run_reaches_the_joined_run (hop : Fin d × Bool → P → P) (reach : List (Fin d × Bool) → P)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (v w : List (Fin d × Bool)) : v.foldr hop (reach w) = reach (v ++ w) := by
  induction v with
  | nil => rfl
  | cons h v ih => rw [List.foldr_cons, ih, List.cons_append, hrs]

/-- 2. The oriented multiplicity of a joined run is the sum of the two runs' oriented multiplicities. -/
theorem the_oriented_multiplicity_of_a_joined_run_is_the_sum (v w : List (Fin d × Bool)) :
    omult hopBack (runDrawing (v ++ w)) = omult hopBack (runDrawing v) + omult hopBack (runDrawing w) := by
  funext x
  simp only [omult, runDrawing, List.count_append, Pi.add_apply]
  push_cast; ring

/-- 3. **The sentence at runs gives D-OM on runs, along runs of hops.** Where every record read at a place reads
the run from the start that reached it only through the run's oriented multiplicity, two runs of one oriented
multiplicity reach places that every record reads alike after every further run of hops. No call 7 is used. -/
theorem the_sentence_at_runs_gives_one_profile_along_runs_to_runs_of_one_oriented_multiplicity {ι : Type*}
    (hop : Fin d × Bool → P → P) (reach : List (Fin d × Bool) → P)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (ρ : ι → P → Bool)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (w w' : List (Fin d × Bool)) (h : omult hopBack (runDrawing w) = omult hopBack (runDrawing w'))
    (v : List (Fin d × Bool)) (k : ι) :
    ρ k (v.foldr hop (reach w)) = ρ k (v.foldr hop (reach w')) := by
  rw [a_run_after_a_run_reaches_the_joined_run hop reach hrs, a_run_after_a_run_reaches_the_joined_run hop reach hrs]
  apply hOM
  rw [the_oriented_multiplicity_of_a_joined_run_is_the_sum, the_oriented_multiplicity_of_a_joined_run_is_the_sum, h]

/-- 4. **The grid's end with records after runs in place of call 7.** Row 529's end holds with its B01 premise
(call 7: places every record reads alike are one) weakened to: places that every record reads alike after every
run of hops are one. The sentence at runs, ruling A and record 108's condition are as in row 529. -/
theorem the_grids_end_with_records_read_after_every_run_in_place_of_call_7 {C ι : Type*}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01runs : ∀ p q : P, (∀ (v : List (Fin d × Bool)) (k : ι), ρ k (v.foldr hop p) = ρ k (v.foldr hop q)) → p = q)
    (hA : ∀ p q : P, ctx p = ctx q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin d → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 :=
  APFOriented.Reached.the_places_the_runs_reach_are_the_grid hop o reach cnt hr0 hrs h0 hs
    (fun (q : List (Fin d × Bool) × ι) (p : P) => ρ q.2 (q.1.foldr hop p)) ctx
    (fun p q hpq => hB01runs p q fun v k => hpq (v, k)) hA
    (fun q w w' e => the_sentence_at_runs_gives_one_profile_along_runs_to_runs_of_one_oriented_multiplicity
      hop reach hrs ρ hOM w w' e q.1 q.2) hnp

/-- 5. Call 7 said at the places gives statement 4's premise: so statement 4 asks less than row 529. -/
theorem call_7_at_the_places_gives_records_after_runs_tell_places_apart {ι : Type*} (hop : Fin d × Bool → P → P)
    (ρ : ι → P → Bool) (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q) :
    ∀ p q : P, (∀ (v : List (Fin d × Bool)) (k : ι), ρ k (v.foldr hop p) = ρ k (v.foldr hop q)) → p = q :=
  fun p q h => hB01 p q fun k => h [] k

/-- 6. **D-OM on runs gives the two local laws.** If runs of one oriented multiplicity reach one place, then at
every place a run reaches, each hop back undoes its hop (either way round) and any two hops commute. -/
theorem one_place_for_one_oriented_multiplicity_gives_the_hop_back_undoing_the_hop_and_hops_commuting
    (hop : Fin d × Bool → P → P) (reach : List (Fin d × Bool) → P)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (hD : ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') → reach w = reach w') :
    (∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), hop (hopBack h) (hop h (reach w)) = reach w) ∧
      ∀ (a b : Fin d × Bool) (w : List (Fin d × Bool)), hop a (hop b (reach w)) = hop b (hop a (reach w)) := by
  refine ⟨fun h w => ?_, fun a b w => ?_⟩
  · rw [← hrs, ← hrs]
    apply hD
    funext x
    rw [omult_runDrawing_cons, omult_runDrawing_cons]
    obtain ⟨i, s⟩ := h
    obtain ⟨j, t⟩ := x
    simp only [hopBack, Prod.mk.injEq]
    by_cases hij : i = j <;> cases s <;> cases t <;> simp [hij]
  · rw [← hrs, ← hrs, ← hrs, ← hrs]
    apply hD
    funext x
    rw [omult_runDrawing_cons, omult_runDrawing_cons, omult_runDrawing_cons, omult_runDrawing_cons]
    ring

/-- A run's oriented multiplicity at the forward hops of the axes, as a count on the axes, one step at a time. -/
theorem forward_count_cons (h : Fin d × Bool) (w : List (Fin d × Bool)) :
    (fun i => omult hopBack (runDrawing (h :: w)) (i, true)) =
      (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + fun i => omult hopBack (runDrawing w) (i, true) := by
  funext i
  rw [omult_runDrawing_cons, Pi.add_apply]
  obtain ⟨j, s⟩ := h
  simp only [hopBack, Bool.not_true, Prod.mk.injEq]
  by_cases hij : j = i
  · subst hij; cases s <;> simp
  · cases s <;> simp [hij, Ne.symm hij]

/-- The runs' forward count equals the oriented multiplicity: two runs have one oriented multiplicity exactly when
their counts at the forward hops agree. -/
theorem one_oriented_multiplicity_exactly_when_one_forward_count (w w' : List (Fin d × Bool)) :
    omult hopBack (runDrawing w) = omult hopBack (runDrawing w') ↔
      (fun i => omult hopBack (runDrawing w) (i, true)) = fun i => omult hopBack (runDrawing w') (i, true) := by
  constructor
  · intro h; rw [h]
  · intro h
    funext x
    obtain ⟨i, s⟩ := x
    cases s
    · have e : ∀ u : List (Fin d × Bool), omult hopBack (runDrawing u) (i, false) =
          -omult hopBack (runDrawing u) (i, true) := fun u => by simp [omult, hopBack]
      rw [e, e, congrFun h i]
    · exact congrFun h i

/-- 7. **The two local laws give D-OM on runs.** If at every place a run reaches each hop back undoes its hop and
any two forward hops commute, then runs of one oriented multiplicity reach one place. (The reached places carry
an action of the whole-number grid: each forward hop is a permutation of them with the hop back its reverse, and
these commute.) -/
theorem the_hop_back_undoing_the_hop_and_hops_commuting_give_one_place_for_one_oriented_multiplicity
    (hop : Fin d × Bool → P → P) (reach : List (Fin d × Bool) → P)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (hback : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), hop (hopBack h) (hop h (reach w)) = reach w)
    (hcomm : ∀ (i j : Fin d) (w : List (Fin d × Bool)), hop (i, true) (hop (j, true) (reach w)) =
      hop (j, true) (hop (i, true) (reach w)))
    (w w' : List (Fin d × Bool)) (h : omult hopBack (runDrawing w) = omult hopBack (runDrawing w')) :
    reach w = reach w' := by
  classical
  let R := {p : P // ∃ u, reach u = p}
  have closed : ∀ (g : Fin d × Bool) (p : R), ∃ u, reach u = hop g p.1 := fun g p => by
    obtain ⟨u, hu⟩ := p.2; exact ⟨g :: u, by rw [hrs, hu]⟩
  let hopR : Fin d × Bool → R → R := fun g p => ⟨hop g p.1, closed g p⟩
  have hbackR : ∀ (g : Fin d × Bool) (p : R), hopR (hopBack g) (hopR g p) = p := fun g p => by
    obtain ⟨u, hu⟩ := p.2
    apply Subtype.ext
    show hop (hopBack g) (hop g p.1) = p.1
    rw [← hu]; exact hback g u
  let σ : Fin d → Equiv.Perm R := fun i =>
    { toFun := hopR (i, true), invFun := hopR (i, false),
      left_inv := fun p => hbackR (i, true) p,
      right_inv := fun p => hbackR (i, false) p }
  have hσc : ∀ i j, Commute (σ i) (σ j) := fun i j => by
    apply Equiv.ext; intro p
    obtain ⟨u, hu⟩ := p.2
    apply Subtype.ext
    show hop (i, true) (hop (j, true) p.1) = hop (j, true) (hop (i, true) p.1)
    rw [← hu]; exact hcomm i j u
  let φ : (Fin d → Multiplicative ℤ) →* Equiv.Perm R :=
    MonoidHom.noncommPiCoprod (fun i => zpowersHom (Equiv.Perm R) (σ i))
      (fun i j _ x y => (hσc i j).zpow_zpow _ _)
  have hφs : ∀ (i : Fin d) (y : Multiplicative ℤ), φ (Pi.mulSingle i y) = σ i ^ (Multiplicative.toAdd y) :=
    fun i y => (MonoidHom.noncommPiCoprod_mulSingle (fun i => zpowersHom (Equiv.Perm R) (σ i)) i y).trans
      (zpowersHom_apply _ _ _)
  have hφ1 : ∀ (i : Fin d) (v : Fin d → Multiplicative ℤ),
      φ (Pi.mulSingle i (Multiplicative.ofAdd 1) * v) = σ i * φ v := fun i v => by
    rw [map_mul, hφs, toAdd_ofAdd, zpow_one]
  have hφ2 : ∀ (i : Fin d) (v : Fin d → Multiplicative ℤ),
      φ (Pi.mulSingle i (Multiplicative.ofAdd (-1)) * v) = (σ i)⁻¹ * φ v := fun i v => by
    rw [map_mul, hφs, toAdd_ofAdd, zpow_neg, zpow_one]
  let cntM : List (Fin d × Bool) → Fin d → Multiplicative ℤ :=
    fun u i => Multiplicative.ofAdd (omult hopBack (runDrawing u) (i, true))
  let o : R := ⟨reach [], [], rfl⟩
  have key : ∀ u : List (Fin d × Bool), (⟨reach u, u, rfl⟩ : R) = φ (cntM u) o := by
    intro u
    induction u with
    | nil =>
      have : cntM [] = 1 := by funext i; simp [cntM, omult, runDrawing]
      rw [this, map_one]; rfl
    | cons g u ih =>
      have hc := congrFun (forward_count_cons g u)
      obtain ⟨i, s⟩ := g
      cases s
      · have e : cntM ((i, false) :: u) = Pi.mulSingle i (Multiplicative.ofAdd (-1)) * cntM u := by
          funext j
          simp only [cntM, Pi.mul_apply, hc j, Pi.add_apply, Pi.neg_apply, Bool.false_eq_true, if_false]
          by_cases hij : j = i
          · subst hij; simp [ofAdd_add]
          · simp [hij]
        rw [e, hφ2, Equiv.Perm.mul_apply, ← ih]
        apply Subtype.ext
        show reach ((i, false) :: u) = hop (i, false) (reach u)
        exact hrs _ _
      · have e : cntM ((i, true) :: u) = Pi.mulSingle i (Multiplicative.ofAdd 1) * cntM u := by
          funext j
          simp only [cntM, Pi.mul_apply, hc j, Pi.add_apply, if_true]
          by_cases hij : j = i
          · subst hij; simp [ofAdd_add]
          · simp [hij]
        rw [e, hφ1, Equiv.Perm.mul_apply, ← ih]
        apply Subtype.ext
        show reach ((i, true) :: u) = hop (i, true) (reach u)
        exact hrs _ _
  have hw : cntM w = cntM w' := by
    funext i; simp only [cntM]; rw [h]
  have := key w
  rw [hw, ← key w'] at this
  exact congrArg Subtype.val this

/-- 8. **D-OM on runs is exactly the two local laws.** Runs of one oriented multiplicity reach one place exactly
when, at every place a run reaches, each hop back undoes its hop and any two forward hops commute. -/
theorem one_place_for_one_oriented_multiplicity_exactly_when_the_hop_back_undoes_the_hop_and_hops_commute
    (hop : Fin d × Bool → P → P) (reach : List (Fin d × Bool) → P)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w)) :
    (∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') → reach w = reach w') ↔
      ((∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), hop (hopBack h) (hop h (reach w)) = reach w) ∧
        ∀ (i j : Fin d) (w : List (Fin d × Bool)),
          hop (i, true) (hop (j, true) (reach w)) = hop (j, true) (hop (i, true) (reach w))) := by
  constructor
  · intro hD
    obtain ⟨h1, h2⟩ :=
      one_place_for_one_oriented_multiplicity_gives_the_hop_back_undoing_the_hop_and_hops_commuting hop reach hrs hD
    exact ⟨h1, fun i j w => h2 (i, true) (j, true) w⟩
  · rintro ⟨h1, h2⟩ w w' e
    exact the_hop_back_undoing_the_hop_and_hops_commuting_give_one_place_for_one_oriented_multiplicity
      hop reach hrs h1 h2 w w' e

/-- 9. **The grid's end from the two local laws, with no call 7 and no sentence at runs.** Where at every place a
run reaches each hop back undoes its hop and any two forward hops commute, and no run with a count other than
nought comes back (record 108's condition), the places reached from one place by runs of hops are the grid of
`d` axes, with the start at nought. Row 529 with its records taken as the places themselves. -/
theorem the_grids_end_from_the_hop_back_undoing_the_hop_and_hops_commuting
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hback : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), hop (hopBack h) (hop h (reach w)) = reach w)
    (hcomm : ∀ (i j : Fin d) (w : List (Fin d × Bool)), hop (i, true) (hop (j, true) (reach w)) =
      hop (j, true) (hop (i, true) (reach w)))
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin d → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 := by
  classical
  exact APFOriented.Reached.the_places_the_runs_reach_are_the_grid hop o reach cnt hr0 hrs h0 hs
    (fun (k : P) (p : P) => decide (p = k)) (fun _ => ()) (fun p q hpq => by simpa using hpq q)
    (fun _ _ => rfl)
    (fun k w w' e => by
      rw [the_hop_back_undoing_the_hop_and_hops_commuting_give_one_place_for_one_oriented_multiplicity
        hop reach hrs hback hcomm w w' e]) hnp

/-- 10. **Control: the laws are not free.** Where each run is its own place (a hop puts the hop on the front of the
run), the two runs of one forward hop on each of two axes, in either order, have one oriented multiplicity and
reach two places: the two forward hops do not commute there, and D-OM on runs fails. -/
theorem control_where_each_run_is_its_own_place_two_runs_of_one_oriented_multiplicity_reach_two_places :
    omult hopBack (runDrawing ([((0 : Fin 2), true), ((1 : Fin 2), true)] : List (Fin 2 × Bool))) =
        omult hopBack (runDrawing ([((1 : Fin 2), true), ((0 : Fin 2), true)] : List (Fin 2 × Bool))) ∧
      List.cons ((0 : Fin 2), true) [((1 : Fin 2), true)] ≠ List.cons ((1 : Fin 2), true) [((0 : Fin 2), true)] := by
  refine ⟨?_, by decide⟩
  funext x
  obtain ⟨i, s⟩ := x
  fin_cases i <;> cases s <;> rfl

end APFSib.MobiusOccupant.GridRuns
