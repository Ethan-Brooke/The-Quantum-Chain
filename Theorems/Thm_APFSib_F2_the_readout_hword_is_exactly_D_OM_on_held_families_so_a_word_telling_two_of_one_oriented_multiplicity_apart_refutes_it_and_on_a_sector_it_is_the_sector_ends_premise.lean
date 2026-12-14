/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_F2_the_readout_hword_is_exactly_D_OM_on_held_families_so_a_word_telling_two_of_one_oriented_multiplicity_apart_refutes_it_and_on_a_sector_it_is_the_sector_ends_premise
title: F2: the readout `hword` is exactly D-OM on held families; so a word telling two of one oriented multiplicity
 apart refutes it, and on a sector it is the sector end's premise
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 14:45: "Proceed", to this seat's next step (F2 of DRAFT v3, M6: "either prove
 hword for the in-budget words on the original occupant, or narrow the family-site ends so they need less than
 it"). Used: row 538 (APFOccupant.OnTheOriginal: one_profile_exactly_when_one_execution_on_in_budget_words,
 reading_a_class, the sector end); row 528 (one number exactly when one oriented multiplicity; a family's number is
 its members' sum); record 154's split as the Seeker's 097 words type it (APFOccupant.Retains507.RetainsOnlyJoint,
 SuccessIsLocal); this packet's tenth file (runs of moves keep one number), eleventh (hword), eighteenth (held
 witnesses) and nineteenth (a ring's number). Basis line: built against master 619393e, BASIS 58; bears on call 7
 and on row 538's record premise; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. `ex` is any property of families; S a sector of held families.
 1. (read_by_moves_exactly_when_alike_on_one_oriented_multiplicity) On a sector of held families, `ex` is read by
    moves (one run, one predicate on the number it makes) exactly when it is alike on one oriented multiplicity.
 2. (alike_on_one_oriented_multiplicity_exactly_when_read_through_the_number_alone) And exactly when it is read
    through the family's own number: the empty run is enough, and the moves add nothing.
 3. (a_property_telling_apart_two_families_of_one_oriented_multiplicity_is_read_by_no_run) So a property that tells
    apart two families of the sector with one oriented multiplicity is read by no run of moves.
 4. (the_elevenths_hword_is_read_by_moves_on_held_families) The eleventh file's `hword` is statement 1's form, word
    by word, on held families.
 5. (hword_is_exactly_D_OM_on_the_sector, hword_is_exactly_that_families_of_the_sector_of_one_oriented_multiplicity
    _are_one_object) On the original occupant, `hword` on a sector of held families is exactly row 538's D-OM on
    that sector, and exactly that families of the sector with one oriented multiplicity are one original object.
 6. (a_word_telling_apart_two_held_families_of_one_oriented_multiplicity_refutes_hword) So one in-budget word that
    runs from one held family and not from another of the same oriented multiplicity refutes `hword`.
 7. (retention_and_locality_on_a_held_sector_give_the_readout) Record 154's split on a sector, retention of only
    the joint reading and success local to the held part, gives the readout there.
 8. (alike_on_one_oriented_multiplicity_is_blind_to_number_keeping_runs, a_run_of_moves_keeps_the_count_of_members,
    two_held_families_of_one_oriented_multiplicity_that_no_run_of_moves_joins) A narrower premise, blindness to
    number-keeping runs, follows from D-OM; but runs keep the count of members, so it says nothing of the empty
    family against the FF and TT rings side by side, which have one oriented multiplicity.
note: What it shows. F2, as DRAFT v3 states it, is not a separate readout bridge: on held families it is exactly
 row 538's D-OM, word by word, and the moves add nothing to it (2). So "prove hword on the original occupant" is
 "prove D-OM on held families", which record 149's finding refutes on Seeker 090's two-member map (Auditor 033:
 one in-budget word tells apart two families of one tally there). By 6, hword fails on any representation of held
 families where such a word exists; this file does not restate the Seeker's theorem. Narrowing is to a
 sector: there hword is exactly the premise of row 538's sector end (statement 5 there), and record 154's split
 gives it (7). A premise narrower than D-OM, blindness to number-keeping runs (8), reaches only families with as
 many members. Not by this file: which sector (record 154; the Seeker's 097 domain); the locality lemma on it;
 F1; G′. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheReadoutARunOfTheOccupantsMovesAWordReadByMovesOnASectorAndWordsAlikeOnOneOrientedMultiplicityOrUnderNumberKeepingRuns
import Definitions.Def_APFSeeker_TheWordsOfTheCompact097Certificate
import Theorems.Thm_APFSib_G_prime_the_occupants_in_step_pair_holds_its_context_and_every_grid_fragment_keeps_every_place_the_number_of_a_family_of_held_rings_exactly_the_parity_of_each_heading
import Theorems.Thm_APFSib_row_538s_premise_from_the_occupants_moves_where_every_word_runs_as_a_run_of_moves_read_by_the_number_families_of_held_rings_of_one_oriented_multiplicity_are_one_object
import Theorems.Thm_APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step

set_option autoImplicit false

namespace APFSib.MobiusOccupant.Readout

open APFPaper1.Continuation APFOriented APFOccupant.AnyRings APFOccupant.OnTheOriginal APFPaper5.K1.SideAndRing

section General

variable {n : ℕ}

theorem runMoves_nil : runMoves ([] : List (Move n)) = id := by
  funext c
  rfl

/-- 1. On a sector of held families, read by moves exactly when alike on one oriented multiplicity. -/
theorem read_by_moves_exactly_when_alike_on_one_oriented_multiplicity (S : FamilyN n → Prop)
    (ex : FamilyN n → Prop) (hS : ∀ fam, S fam → HeldFam fam) :
    ReadByMoves S ex ↔ AlikeOnOneOM S ex := by
  constructor
  · rintro ⟨run, Rd, h⟩ fam fam' hs hs' e
    rw [h fam hs, h fam' hs']
    have hn := (one_number_exactly_when_one_oriented_multiplicity _ _).2 e
    have k := TwinRespectRuns.along_every_run_of_the_occupants_moves_families_of_held_rings_of_one_number_stay_of_one_number
      run fam fam' (hS fam hs) (hS fam' hs') hn
    unfold runMoves
    rw [k]
  · intro h
    refine ⟨[], fun N => ∃ fam0, S fam0 ∧ numN (tallyN fam0) = N ∧ ex fam0, fun fam hs => ?_⟩
    rw [runMoves_nil, List.map_id]
    constructor
    · intro e
      exact ⟨fam, hs, rfl, e⟩
    · rintro ⟨fam0, hs0, hn, e0⟩
      exact (h fam0 fam hs0 hs ((one_number_exactly_when_one_oriented_multiplicity _ _).1 hn)).1 e0

/-- 2. Alike on one oriented multiplicity exactly when read through the family's own number. -/
theorem alike_on_one_oriented_multiplicity_exactly_when_read_through_the_number_alone (S : FamilyN n → Prop)
    (ex : FamilyN n → Prop) :
    AlikeOnOneOM S ex ↔ ∃ Rd : (Fin n → GaussianInt) → Prop, ∀ fam, S fam → (ex fam ↔ Rd (numN (tallyN fam))) := by
  constructor
  · intro h
    refine ⟨fun N => ∃ fam0, S fam0 ∧ numN (tallyN fam0) = N ∧ ex fam0, fun fam hs => ⟨fun e => ⟨fam, hs, rfl, e⟩, ?_⟩⟩
    rintro ⟨fam0, hs0, hn, e0⟩
    exact (h fam0 fam hs0 hs ((one_number_exactly_when_one_oriented_multiplicity _ _).1 hn)).1 e0
  · rintro ⟨Rd, h⟩ fam fam' hs hs' e
    rw [h fam hs, h fam' hs', (one_number_exactly_when_one_oriented_multiplicity _ _).2 e]

/-- 3. A property that tells apart two families of the sector with one oriented multiplicity is read by no run. -/
theorem a_property_telling_apart_two_families_of_one_oriented_multiplicity_is_read_by_no_run
    (S : FamilyN n → Prop) (ex : FamilyN n → Prop) (hS : ∀ fam, S fam → HeldFam fam) (fam fam' : FamilyN n)
    (hs : S fam) (hs' : S fam') (e : omult oppN (tallyN fam) = omult oppN (tallyN fam'))
    (hne : ¬ (ex fam ↔ ex fam')) : ¬ ReadByMoves S ex := fun h =>
  hne ((read_by_moves_exactly_when_alike_on_one_oriented_multiplicity S ex hS).1 h fam fam' hs hs' e)

/-- 7. Record 154's split on a sector gives the readout there. -/
theorem retention_and_locality_on_a_held_sector_give_the_readout {Hold : Type*} (S : FamilyN n → Prop)
    (ex : FamilyN n → Prop) (π : FamilyN n → Hold) (hS : ∀ fam, S fam → HeldFam fam)
    (hR : APFOccupant.Retains507.RetainsOnlyJoint {fam | S fam} id (fun fam => omult oppN (tallyN fam)) π)
    (hL : APFOccupant.Retains507.SuccessIsLocal {fam | S fam} π (fun (_ : Unit) fam => ex fam)) :
    ReadByMoves S ex := by
  rw [read_by_moves_exactly_when_alike_on_one_oriented_multiplicity S ex hS]
  intro fam fam' hs hs' e
  exact hL () fam hs fam' hs' (hR fam hs fam' hs' e)

/-- 8. Alike on one oriented multiplicity is blind to number-keeping runs. -/
theorem alike_on_one_oriented_multiplicity_is_blind_to_number_keeping_runs (S : FamilyN n → Prop)
    (ex : FamilyN n → Prop) (h : AlikeOnOneOM S ex) : AlikeUnderNumberKeepingRuns S ex :=
  fun _ fam hs hs' hn => h fam _ hs hs' ((one_number_exactly_when_one_oriented_multiplicity _ _).1 hn.symm)

/-- 8. A run of moves keeps the count of members. -/
theorem a_run_of_moves_keeps_the_count_of_members (run : List (Move n)) (fam : FamilyN n) :
    (fam.map (runMoves run)).length = fam.length :=
  List.length_map _

end General

/-- 8. The empty family, and the FF and TT rings side by side: held, of one oriented multiplicity, and joined by
no run of moves either way. -/
theorem two_held_families_of_one_oriented_multiplicity_that_no_run_of_moves_joins :
    ∃ fam fam' : FamilyN 2, HeldFam fam ∧ HeldFam fam' ∧
      omult oppN (tallyN fam) = omult oppN (tallyN fam') ∧
      ∀ run : List (Move 2), fam.map (runMoves run) ≠ fam' ∧ fam'.map (runMoves run) ≠ fam := by
  let cFF : CtxN 2 := fun _ => Bridge.heldWay false false
  let cTT : CtxN 2 := fun _ => Bridge.heldWay true true
  refine ⟨[], [cFF, cTT], ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp at hc
  · intro c hc k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Bridge.heldWay_held false false
    · exact Bridge.heldWay_held true true
  · apply (one_number_exactly_when_one_oriented_multiplicity _ _).1
    rw [a_familys_number_is_its_members_sum, a_familys_number_is_its_members_sum]
    funext k
    simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, Pi.add_apply, Pi.zero_apply]
    rw [Calibration.a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way,
      Calibration.a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way]
    simp only [cFF, cTT, (Bridge.heldWay_marks false false).1, (Bridge.heldWay_marks false false).2,
      (Bridge.heldWay_marks true true).1, (Bridge.heldWay_marks true true).2]
    decide
  · intro run
    constructor
    · intro h
      have := congrArg List.length h
      simp at this
    · intro h
      have := congrArg List.length h
      simp at this

section Original

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*} {R : Context → Type*}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
  (C : Context → NNReal) (g : Context)

/-- 4. The eleventh file's `hword` is statement 1's form, word by word, on held families. -/
theorem the_elevenths_hword_is_read_by_moves_on_held_families {n : ℕ} (rep : FamilyN n → Raw g) :
    (∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
      ∃ (run : List ((Fin n → Bool) ⊕ (Fin n → Bool) ⊕ Equiv.Perm (Fin n))) (Rd : (Fin n → GaussianInt) → Prop),
        ∀ fam : FamilyN n, (∀ c ∈ fam, ∀ k, held (c k)) →
          ((∃ z, Executes step v.2 (rep fam) z) ↔
            Rd (numN (tallyN (fam.map fun c => run.foldr
              (Sum.elim (fun (ins : Fin n → Bool) (c : CtxN n) => OwnSteps.ownStepCtx ins c)
                (Sum.elim (fun (S : Fin n → Bool) (c : CtxN n) (k : Fin n) => if S k then knock (c k) else c k)
                  (fun (σ : Equiv.Perm (Fin n)) (c : CtxN n) => c ∘ σ))) c))))) ↔
      ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
        ReadByMoves HeldFam (fun fam => ∃ z, Executes step v.2 (rep fam) z) :=
  Iff.rfl

/-- 5. On a sector of held families, `hword` is exactly row 538's D-OM on the sector. -/
theorem hword_is_exactly_D_OM_on_the_sector {n : ℕ} (S : FamilyN n → Prop) (hS : ∀ fam, S fam → HeldFam fam)
    (rep : FamilyN n → Raw g) :
    (∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
        ReadByMoves S (fun fam => ∃ z, Executes step v.2 (rep fam) z)) ↔
      ∀ fam fam', S fam → S fam' → omult oppN (tallyN fam) = omult oppN (tallyN fam') →
        ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
          ((∃ z, Executes step v.2 (rep fam) z) ↔ (∃ z, Executes step v.2 (rep fam') z)) := by
  constructor
  · intro h fam fam' hs hs' e v hv
    exact (read_by_moves_exactly_when_alike_on_one_oriented_multiplicity S _ hS).1 (h v hv) fam fam' hs hs' e
  · intro h v hv
    exact (read_by_moves_exactly_when_alike_on_one_oriented_multiplicity S _ hS).2
      (fun fam fam' hs hs' e => h fam fam' hs hs' e v hv)

/-- 5. On a sector of held families, `hword` is exactly that families of the sector with one oriented
multiplicity are one original object. -/
theorem hword_is_exactly_that_families_of_the_sector_of_one_oriented_multiplicity_are_one_object {n : ℕ}
    (S : FamilyN n → Prop) (hS : ∀ fam, S fam → HeldFam fam) (rep : FamilyN n → Raw g) :
    (∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
        ReadByMoves S (fun fam => ∃ z, Executes step v.2 (rep fam) z)) ↔
      ∀ fam fam', S fam → S fam' → omult oppN (tallyN fam) = omult oppN (tallyN fam') →
        APFB01.physicalClass (Cont step resource calibration C g) (rep fam) =
          APFB01.physicalClass (Cont step resource calibration C g) (rep fam') := by
  rw [hword_is_exactly_D_OM_on_the_sector step resource calibration C g S hS rep]
  constructor
  · intro h fam fam' hs hs' e
    apply Quot.sound
    funext w
    exact propext (((one_profile_exactly_when_one_execution_on_in_budget_words step resource calibration C g _ _).2
      (h fam fam' hs hs' e)) w)
  · intro h fam fam' hs hs' e
    apply (one_profile_exactly_when_one_execution_on_in_budget_words step resource calibration C g _ _).1
    intro w
    have r := congrArg (fun o => profileReading step resource calibration C g w o) (h fam fam' hs hs' e)
    simp only [reading_a_class] at r
    exact decide_eq_decide.1 r

/-- 6. One in-budget word that runs from one held family and not from another of the same oriented multiplicity
refutes `hword`. -/
theorem a_word_telling_apart_two_held_families_of_one_oriented_multiplicity_refutes_hword {n : ℕ}
    (rep : FamilyN n → Raw g) (fam fam' : FamilyN n) (hs : HeldFam fam) (hs' : HeldFam fam')
    (e : omult oppN (tallyN fam) = omult oppN (tallyN fam')) (v : WordFrom Frag g)
    (hv : calibration g (resource g v) ≤ C g)
    (hne : ¬ ((∃ z, Executes step v.2 (rep fam) z) ↔ (∃ z, Executes step v.2 (rep fam') z))) :
    ¬ ∀ v : WordFrom Frag g, calibration g (resource g v) ≤ C g →
        ReadByMoves HeldFam (fun fam => ∃ z, Executes step v.2 (rep fam) z) := fun h =>
  a_property_telling_apart_two_families_of_one_oriented_multiplicity_is_read_by_no_run HeldFam _ (fun _ h => h)
    fam fam' hs hs' e hne (h v hv)

end Original

end APFSib.MobiusOccupant.Readout
