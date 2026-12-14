/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_TheReadoutARunOfTheOccupantsMovesAWordReadByMovesOnASectorAndWordsAlikeOnOneOrientedMultiplicityOrUnderNumberKeepingRuns
title: The readout: a run of the occupant's moves, a word read by moves on a sector, and words alike on one oriented
 multiplicity or under number-keeping runs
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 14:45: "Proceed", to this seat's next step of 13:55 (take up F2, DRAFT v3's
 readout bridge `hword`, M6). Used: the any-rings occupant (APFOccupant.AnyRings: CtxN, FamilyN, tallyN, numN,
 oppN); oriented multiplicity (APFOriented.omult); the occupant's moves (APFSib.MobiusOccupant.OwnSteps.ownStepCtx;
 the K1 ring's knock and held). Basis line: built against master 619393e, BASIS 58; bears on call 7 (B01 read for
 records) and row 538's record premise; no counted end imports it.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words. `ex` is any property of families (for a word, "it executes from the family's raw possibility").
 1. (Move) A move of the occupant on n rings: an own step with a side for each ring, a knock of the chosen rings,
    or an exchange of rings.
 2. (runMoves) A run of moves done to one context, as row 538's tie (the eleventh file) writes it.
 3. (HeldFam) A family all of whose members' rings are held.
 4. (ReadByMoves) `ex` is read by moves on a sector: one run and one predicate on numbers such that, for every
    family of the sector, `ex` holds exactly when the predicate holds of the number the run makes from it. On held
    families this is the eleventh file's `hword`, word by word.
 5. (AlikeOnOneOM) `ex` is alike on one oriented multiplicity on a sector: row 538's D-OM, word by word.
 6. (AlikeUnderNumberKeepingRuns) `ex` cannot tell a held family of the sector from its image under any run of
    moves that keeps the family's number.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_occupants_moves_on_held_rings_own_steps_knocks_on_any_rings_and_exchanges_of_rings_all_respect_the_twin_so_along_any_run_of_them_families_of_one_number_stay_of_one_number

set_option autoImplicit false

namespace APFSib.MobiusOccupant.Readout

open APFOriented APFOccupant.AnyRings APFSib.MobiusOccupant.OwnSteps APFPaper5.K1.SideAndRing

variable {n : ℕ}

/-- 1. A move of the occupant on n rings. -/
abbrev Move (n : ℕ) : Type := (Fin n → Bool) ⊕ (Fin n → Bool) ⊕ Equiv.Perm (Fin n)

/-- 2. A run of moves done to one context. -/
def runMoves (run : List (Move n)) (c : CtxN n) : CtxN n :=
  run.foldr
    (Sum.elim (fun (ins : Fin n → Bool) (c : CtxN n) => ownStepCtx ins c)
      (Sum.elim (fun (S : Fin n → Bool) (c : CtxN n) (k : Fin n) => if S k then knock (c k) else c k)
        (fun (σ : Equiv.Perm (Fin n)) (c : CtxN n) => c ∘ σ))) c

/-- 3. A family all of whose members' rings are held. -/
def HeldFam (fam : FamilyN n) : Prop := ∀ c ∈ fam, ∀ k, held (c k)

/-- 4. A property of families read by moves on a sector. -/
def ReadByMoves (S : FamilyN n → Prop) (ex : FamilyN n → Prop) : Prop :=
  ∃ (run : List (Move n)) (Rd : (Fin n → GaussianInt) → Prop),
    ∀ fam, S fam → (ex fam ↔ Rd (numN (tallyN (fam.map (runMoves run)))))

/-- 5. A property of families alike on one oriented multiplicity, on a sector. -/
def AlikeOnOneOM (S : FamilyN n → Prop) (ex : FamilyN n → Prop) : Prop :=
  ∀ fam fam', S fam → S fam' → omult oppN (tallyN fam) = omult oppN (tallyN fam') → (ex fam ↔ ex fam')

/-- 6. A property of families blind to every number-keeping run of moves, on a sector. -/
def AlikeUnderNumberKeepingRuns (S : FamilyN n → Prop) (ex : FamilyN n → Prop) : Prop :=
  ∀ (run : List (Move n)) fam, S fam → S (fam.map (runMoves run)) →
    numN (tallyN (fam.map (runMoves run))) = numN (tallyN fam) → (ex fam ↔ ex (fam.map (runMoves run)))

end APFSib.MobiusOccupant.Readout
