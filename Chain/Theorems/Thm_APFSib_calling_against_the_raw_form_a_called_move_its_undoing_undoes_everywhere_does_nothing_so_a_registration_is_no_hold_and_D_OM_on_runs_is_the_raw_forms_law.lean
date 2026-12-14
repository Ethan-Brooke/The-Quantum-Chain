/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_calling_against_the_raw_form_a_called_move_its_undoing_undoes_everywhere_does_nothing_so_a_registration_is_no_hold_and_D_OM_on_runs_is_the_raw_forms_law
title: Calling against the raw form: a called move that its undoing undoes everywhere does nothing, so a
 registration is no hold; and D-OM on runs is the raw form's law
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 21:19 ("These are like laws of form - each hop back undoes its hop; any two
 hops commute") and 21:21 ("Yes - let's check this against paper 37"), to Sib's offer of 21:20 to type the raw-form
 tie and the calling collapse. A direction, not a ruling. Checked against Paper 37, Collapse as Realignment, v0.20
 (September 2026): its coherent hold (Definition 2.1: alternatives still available for admitted recombination),
 its registered record and permanence (Definition 2.2: permanence a further claim about recovery in a named
 class of continuations) and its section 7 (a round trip is allowed and costs at least twice the floor; an
 irreversibility claim needs an obstruction to the recovery class or a permanence premise). Used: this packet's
 RawEq, IsSheet, raw_equality_is_equality_of_oriented_multiplicity and the sixth file's statement 8; the master's
 omult, runDrawing and hopBack (row 517).
status: PROVED (standard axioms at most). No definitions.
statement: in words.
 1. Runs of one oriented multiplicity reach one place exactly when runs of one raw form do (their drawings differ
    by hops drawn beside their hops back): D-OM on runs is the raw form's law.
 2. So the raw form's law on runs is exactly the two local laws: the hop back undoes the hop, and hops commute.
 3. A called move (done again, it is the move done once) that another move undoes at every state does nothing.
 4. On the grid: a hop that is called at the reached places and that its hop back undoes there does nothing. The
    grid's hops cannot be called: calling is set aside.
 5. A called move that does something is not one to one, so it is no hold (record 179, clause 1).
 6. Control: on two states, the move that registers true is called, and the move that writes false recovers the
    state false after it; but no move undoes it at every state.
 7. Control: on the whole numbers the two laws hold and the hop done twice is not the hop done once.
note: What it shows. The author's reading of 21:19, made exact: the grid's two laws are the raw form's laws said of
 hops, Laws of Form's crossing with the twin as the return and the unordered space, with calling set aside (1, 2, 7).
 Calling and the undoing cannot meet in a move that does anything (3, 4): a registration, which a record read again
 does not change, merges states, so it is no hold and nothing undoes it at every state (5). Against Paper 37: this
 is its coherent hold and registered record seen from the calculus. It gives a minimal permanence that Paper 37
 leaves to a premise, namely no uniform undoing of a registration; it does not give Paper 37's permanence, since one
 earlier state can still be recovered (6), as Paper 37's section 7 and Definition 2.2 require. Paper 37 asks that a
 reverse be an admitted process, not a mathematical inverse, and that a round trip still costs; the two laws are
 said of states and leave both obligations where they are. Not shown: the two laws on the occupant; that the
 occupant's registration is a called move. No count change is claimed. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_runs_a_run_after_a_run_is_a_run_so_the_sentence_at_runs_gives_D_OM_on_runs_and_D_OM_on_runs_is_exactly_hops_commuting_and_the_hop_back_undoing_the_hop
import Theorems.Thm_APFSib_oriented_multiplicity_is_the_raw_forms_own_reading_where_a_mark_beside_its_twin_is_nothing_given_a_twin_that_moves_every_mark_and_on_E4_the_twin_crosses_both_outputs

set_option autoImplicit false

namespace APFSib.MobiusOccupant.CallingAndTheRawForm

open APFOriented APFSib.MobiusOccupant APFSib.MobiusOccupant.GridRuns

variable {P : Type*} {d : ℕ}

/-- The hop back is its own undoing. -/
theorem hopBack_hopBack (h : Fin d × Bool) : hopBack (hopBack h) = h := by
  obtain ⟨i, b⟩ := h; simp [hopBack]

/-- The forward hops are a sheet of the hop back: of each hop and its hop back, exactly one is forward. -/
theorem the_forward_hops_are_a_sheet_of_the_hop_back :
    IsSheet (hopBack : Fin d × Bool → Fin d × Bool) (fun h => h.2 = true) := by
  intro h; obtain ⟨i, b⟩ := h; cases b <;> simp [hopBack]

/-- 1. **D-OM on runs is the raw form's law.** Runs of one oriented multiplicity reach one place exactly when runs
whose drawings are raw-equal (they differ by hops drawn beside their hops back) reach one place. -/
theorem one_place_for_one_oriented_multiplicity_exactly_when_one_place_for_one_raw_form
    (reach : List (Fin d × Bool) → P) :
    (∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') → reach w = reach w') ↔
      ∀ w w', RawEq hopBack (runDrawing w) (runDrawing w') → reach w = reach w' := by
  classical
  constructor
  · intro hD w w' hr
    exact hD w w' ((raw_equality_is_equality_of_oriented_multiplicity hopBack hopBack_hopBack
      (fun h => h.2 = true) the_forward_hops_are_a_sheet_of_the_hop_back _ _).1 hr)
  · intro hR w w' e
    exact hR w w' ((raw_equality_is_equality_of_oriented_multiplicity hopBack hopBack_hopBack
      (fun h => h.2 = true) the_forward_hops_are_a_sheet_of_the_hop_back _ _).2 e)

/-- 2. **So the raw form's law on runs is exactly the two local laws.** Runs of one raw form reach one place exactly
when, at every place a run reaches, each hop back undoes its hop and any two forward hops commute. -/
theorem one_place_for_one_raw_form_exactly_when_the_hop_back_undoes_the_hop_and_hops_commute
    (hop : Fin d × Bool → P → P) (reach : List (Fin d × Bool) → P)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w)) :
    (∀ w w', RawEq hopBack (runDrawing w) (runDrawing w') → reach w = reach w') ↔
      ((∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), hop (hopBack h) (hop h (reach w)) = reach w) ∧
        ∀ (i j : Fin d) (w : List (Fin d × Bool)),
          hop (i, true) (hop (j, true) (reach w)) = hop (j, true) (hop (i, true) (reach w))) := by
  rw [← one_place_for_one_oriented_multiplicity_exactly_when_one_place_for_one_raw_form]
  exact one_place_for_one_oriented_multiplicity_exactly_when_the_hop_back_undoes_the_hop_and_hops_commute hop reach hrs

/-- 3. **Calling against the undoing.** A move that is called (done again, it is the move done once) and that
another move undoes at every state does nothing. -/
theorem a_called_move_that_is_undone_at_every_state_does_nothing (f g : P → P) (hcall : ∀ p, f (f p) = f p)
    (hundo : ∀ p, g (f p) = p) (p : P) : f p = p := by
  have e := hundo (f p)
  rw [hcall, hundo] at e
  exact e.symm

/-- 4. **On the grid.** A hop that is called at every place a run reaches, and that its hop back undoes there (the
first local law), does nothing at those places. So the grid's hops cannot be called: calling is set aside. -/
theorem a_called_hop_that_its_hop_back_undoes_does_nothing (hop : Fin d × Bool → P → P)
    (reach : List (Fin d × Bool) → P)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (hback : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), hop (hopBack h) (hop h (reach w)) = reach w)
    (h : Fin d × Bool) (hcall : ∀ w, hop h (hop h (reach w)) = hop h (reach w)) (w : List (Fin d × Bool)) :
    hop h (reach w) = reach w := by
  have e := hback h (h :: w)
  rw [hrs, hcall, hback] at e
  exact e.symm

/-- 5. **A called move that does something is not one to one.** It sends a state and the state it makes to one
state. So it is no hold (record 179's first clause: a hold sends held states to held states one to one). -/
theorem a_called_move_that_does_something_is_not_one_to_one (f : P → P) (hcall : ∀ p, f (f p) = f p) (p : P)
    (hp : f p ≠ p) : ¬ Function.Injective f :=
  fun hinj => hp (hinj (hcall p))

/-- 6. **Control: a called move can be undone at one state.** On two states, the move that registers `true` is
called, and the move that writes `false` recovers the state `false` after it; but no move undoes it at every
state (by 3, since it does something). Recovery of one earlier state is not ruled out by calling. -/
theorem control_a_called_move_can_be_undone_at_one_state_but_not_at_every_state :
    (∀ p : Bool, (fun _ : Bool => true) ((fun _ : Bool => true) p) = (fun _ : Bool => true) p) ∧
      (fun _ : Bool => false) ((fun _ : Bool => true) false) = false ∧
      ¬ ∃ g : Bool → Bool, ∀ p, g ((fun _ : Bool => true) p) = p := by
  refine ⟨fun _ => rfl, rfl, ?_⟩
  rintro ⟨g, hg⟩
  have := a_called_move_that_is_undone_at_every_state_does_nothing (fun _ : Bool => true) g (fun _ => rfl) hg false
  exact Bool.noConfusion this

/-- 7. **Control: the raw form's laws hold where nothing is called.** On the whole numbers with one axis, the hop
forward adds one and the hop back takes one away: each hop back undoes its hop, the hops commute, and the hop done
twice is not the hop done once. -/
theorem control_on_the_whole_numbers_the_two_laws_hold_and_no_hop_is_called :
    (∀ (h : Fin 1 × Bool) (x : ℤ), (fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) (hopBack h)
        ((fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) h x) = x) ∧
      (∀ (a b : Fin 1 × Bool) (x : ℤ),
        (fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) a
            ((fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) b x) =
          (fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) b
            ((fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) a x)) ∧
      ∀ (h : Fin 1 × Bool) (x : ℤ),
        (fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) h
            ((fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) h x) ≠
          (fun (g : Fin 1 × Bool) (y : ℤ) => if g.2 then y + 1 else y - 1) h x := by
  refine ⟨fun h x => ?_, fun a b x => ?_, fun h x => ?_⟩
  · obtain ⟨i, s⟩ := h; cases s <;> simp [hopBack]
  · obtain ⟨i, s⟩ := a; obtain ⟨j, t⟩ := b; cases s <;> cases t <;> simp
  · obtain ⟨i, s⟩ := h; cases s <;> simp

end APFSib.MobiusOccupant.CallingAndTheRawForm
