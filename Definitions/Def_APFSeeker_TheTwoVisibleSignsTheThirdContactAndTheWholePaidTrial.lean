/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_TheTwoVisibleSignsTheThirdContactAndTheWholePaidTrial
title: The two visible signs, the third contact and the whole paid trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: Fixed commands on the first ring, reached cuts, profiles and complete histories for the extra contact.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_E4OnK1sSideAndRingTwoMovesTheStatesReachedFromTheRestsThreeReadingsAndCertificatesOfTheirCausalStates
import Theorems.Thm_APFSeeker_all_first_sign_questions_retain_the_complete_original_trial_and_spent_keys
import Theorems.Thm_APFSeeker_every_later_policy_and_every_budget_read_the_same_answers_after_value_agreement

set_option autoImplicit false

namespace Seeker.Timing299

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached atPhase)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open APFSib.E4Ring (ofCode rawMarks37)
open APFSib.Predictor (SameFuture)

abbrev Script := List (Fin 3)

/-- The first, second and third cuts on the low return after four highs. -/
def returning (k : ℕ) : Script := [1,1,1,1] ++ List.replicate k 0

/-- Same counts, opposite order of the last two commands. -/
def early : Script := [1,0,0,0,1,0]
def late : Script := [1,0,0,0,0,1]

/-- The extra contact followed by low updates. The final question is separate. -/
def intervene (k : ℕ) : Script := 2 :: List.replicate k 0

def circuit (u : Script) : APFSib.E4Ring.St := (false,run (Interface149.eight 0) u)

def outputs (u : Script) := rawMarks37 (circuit u)

noncomputable def room (n : Fin 4) (u : Script) : Room :=
  result (reached 0 n.val home) u

def ready (n : Fin 4) := atPhase 0 (reached 0 n.val home) 0

/-- No positive read is inferred from a failed guard. -/
def offer (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4)
    (u v : Script) (expected : Bool) : Prop :=
  let x := room n u
  let y := result x v
  Complete C hr b (prefixAt n u) x ∧
  Complete C hr b ((prefixAt n u).append (commands v)) y ∧
  charge (probeAt n u v) = keys ∧
  (InClass C gTwo (launch b) ⟨gTwo,probeAt n u v⟩ ↔ expected = true) ∧
  (Cells151.residual C x ⟨gTwo,(commands v).append inspect⟩ ↔ expected = true) ∧
  (expected = true → Complete C hr b (probeAt n u v) y)

/-- The tested implication on this command sector. A list of existing
    distinctions is fixed before looking at any subsequent tests. -/
def listedSuffice (C : NNReal) (n : Fin 4) : Prop :=
  ∀ u v, SignInputs.listed (room n u) = SignInputs.listed (room n v) →
    Cells151.residual C (room n u) = Cells151.residual C (room n v)

/-- Equality after waiting includes the full spent-prefix comparison,
    even for a suffix that changes the ambient context. -/
def closed (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4)
    (u v : Script) : Prop :=
  let x := room n u
  let y := room n v
  Complete C hr b (prefixAt n u) x ∧ Complete C hr b (prefixAt n v) y ∧
  agrees x y ∧ Return297.stillAlike x y ∧
  InClass C gTwo x = InClass C gTwo y ∧
  Cells151.residual C x = Cells151.residual C y ∧
  ∀ {g : Ctx} (w : Word Fr gTwo g),
    InClass C gTwo (launch b) ⟨g,(prefixAt n u).append w⟩ ↔
    InClass C gTwo (launch b) ⟨g,(prefixAt n v).append w⟩

def separates (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4)
    (u v w : Script) : Prop :=
  let x := room n u
  let y := room n v
  SameFuture APFSib.E4Ring.move rawMarks37 (context89 x.2 0) (context89 y.2 0) ∧
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ context89 x.2 1 = context89 y.2 1) ∧
  SignInputs.listed x = SignInputs.listed y ∧
  offer C hr b n u w true ∧ offer C hr b n v w false ∧
  InClass C gTwo x ≠ InClass C gTwo y ∧
  Cells151.residual C x ≠ Cells151.residual C y

end Seeker.Timing299
