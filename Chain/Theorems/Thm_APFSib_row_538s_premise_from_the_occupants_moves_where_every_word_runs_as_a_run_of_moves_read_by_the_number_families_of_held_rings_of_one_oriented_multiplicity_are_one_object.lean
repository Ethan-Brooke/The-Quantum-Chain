/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_row_538s_premise_from_the_occupants_moves_where_every_word_runs_as_a_run_of_moves_read_by_the_number_families_of_held_rings_of_one_oriented_multiplicity_are_one_object
title: Row 538's premise from the occupant's moves: where every word runs as a run of moves read by the number,
 families of held rings of one oriented multiplicity are one object
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 22:13 ("Proceed"), to Sib's plan of 22:12 (draft the families' tee-up, type
 the row 538 tie, test grid-hop definitions). A direction, not a ruling. Used: row 538's
 one_profile_exactly_when_one_execution_on_in_budget_words and its object (the B01 class under the original
 profile), row 528's one number iff one oriented multiplicity, this packet's tenth file, statement 6.
status: PROVED (standard axioms). No definitions.
statement: in words. Fix one original context and a family map rep, as row 538 does.
 1. Suppose every in-budget original word, run from rep of a family of held rings, runs as some run of the
    occupant's moves done to every member (own steps, knocks on any rings, exchanges of rings), read through the
    number of the family that run makes. Then families of held rings of one oriented multiplicity run alike on every
    in-budget word: row 538's D-OM on the family map, on held families.
 2. So such families are one original object, with B01's premise as row 538 proves it and no call 7.
note: What it shows. The family side's open step, said on the original occupant, is exactly the premise hword: how
 the original words act on represented families. If every word acts as the occupant's moves done member by member,
 and its outcome is read through the number (the oriented-multiplicity sentence for the run's end), D-OM on the
 family map is a theorem. Not shown: hword, on any family map; that rep sends held families anywhere in particular.
 No count change is claimed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_end_at_one_tally_on_the_original_occupant_its_object_and_records_pinned_B01s_premise_proved_and_its_record_premise_exactly_D_OM_on_the_family_map
import Theorems.Thm_APFSib_the_occupants_moves_on_held_rings_own_steps_knocks_on_any_rings_and_exchanges_of_rings_all_respect_the_twin_so_along_any_run_of_them_families_of_one_number_stay_of_one_number

set_option autoImplicit false

namespace APFSib.MobiusOccupant.RowFiveThirtyEightTie

open APFPaper1.Continuation APFOriented APFOccupant.OnTheOriginal APFOccupant.AnyRings
open APFSib.MobiusOccupant.OwnSteps APFSib.MobiusOccupant.TwinRespectRuns APFPaper5.K1.SideAndRing

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*} {R : Context → Type*}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
  (C : Context → NNReal) (g : Context)

/-- 1. **Row 538's premise from the occupant's moves.** Suppose every in-budget original word, run from the raw
possibility of a family of held rings, runs as some run of the occupant's moves done to every member (own steps,
knocks on any rings, exchanges of rings), read through the number of the family it makes. Then row 538's D-OM on
the family map holds for families of held rings: families of one oriented multiplicity run alike on every
in-budget word. -/
theorem where_every_word_runs_as_the_occupants_moves_read_by_the_number_D_OM_holds_on_the_family_map {n : ℕ}
    (rep : FamilyN n → Raw g)
    (hword : ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
      ∃ (run : List ((Fin n → Bool) ⊕ (Fin n → Bool) ⊕ Equiv.Perm (Fin n))) (Rd : (Fin n → GaussianInt) → Prop),
        ∀ fam : FamilyN n, (∀ c ∈ fam, ∀ k, held (c k)) →
          ((∃ z, Executes step v.2 (rep fam) z) ↔
            Rd (numN (tallyN (fam.map fun c => run.foldr
              (Sum.elim (fun (ins : Fin n → Bool) (c : CtxN n) => ownStepCtx ins c)
                (Sum.elim (fun (S : Fin n → Bool) (c : CtxN n) (k : Fin n) => if S k then knock (c k) else c k)
                  (fun (σ : Equiv.Perm (Fin n)) (c : CtxN n) => c ∘ σ))) c)))))
    (fam fam' : FamilyN n) (hs : ∀ c ∈ fam, ∀ k, held (c k)) (hs' : ∀ c ∈ fam', ∀ k, held (c k))
    (h : omult oppN (tallyN fam) = omult oppN (tallyN fam')) :
    ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
      ((∃ z, Executes step v.2 (rep fam) z) ↔ (∃ z, Executes step v.2 (rep fam') z)) := by
  intro v hv
  obtain ⟨run, Rd, hR⟩ := hword v hv
  rw [hR fam hs, hR fam' hs']
  have hn : numN (tallyN fam) = numN (tallyN fam') := (one_number_exactly_when_one_oriented_multiplicity _ _).2 h
  rw [along_every_run_of_the_occupants_moves_families_of_held_rings_of_one_number_stay_of_one_number run fam fam'
    hs hs' hn]

/-- 2. **So families of held rings of one oriented multiplicity are one original object**, with B01's premise as row
538 proves it and no call 7. -/
theorem where_every_word_runs_as_the_occupants_moves_families_of_held_rings_of_one_oriented_multiplicity_are_one
    {n : ℕ} (rep : FamilyN n → Raw g)
    (hword : ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
      ∃ (run : List ((Fin n → Bool) ⊕ (Fin n → Bool) ⊕ Equiv.Perm (Fin n))) (Rd : (Fin n → GaussianInt) → Prop),
        ∀ fam : FamilyN n, (∀ c ∈ fam, ∀ k, held (c k)) →
          ((∃ z, Executes step v.2 (rep fam) z) ↔
            Rd (numN (tallyN (fam.map fun c => run.foldr
              (Sum.elim (fun (ins : Fin n → Bool) (c : CtxN n) => ownStepCtx ins c)
                (Sum.elim (fun (S : Fin n → Bool) (c : CtxN n) (k : Fin n) => if S k then knock (c k) else c k)
                  (fun (σ : Equiv.Perm (Fin n)) (c : CtxN n) => c ∘ σ))) c)))))
    (fam fam' : FamilyN n) (hs : ∀ c ∈ fam, ∀ k, held (c k)) (hs' : ∀ c ∈ fam', ∀ k, held (c k))
    (h : omult oppN (tallyN fam) = omult oppN (tallyN fam')) :
    APFB01.physicalClass (Cont step resource calibration C g) (rep fam) =
      APFB01.physicalClass (Cont step resource calibration C g) (rep fam') := by
  apply Quot.sound
  funext w
  exact propext (((one_profile_exactly_when_one_execution_on_in_budget_words step resource calibration C g _ _).2
    (where_every_word_runs_as_the_occupants_moves_read_by_the_number_D_OM_holds_on_the_family_map step resource
      calibration C g rep hword fam fam' hs hs' h)) w)

end APFSib.MobiusOccupant.RowFiveThirtyEightTie
