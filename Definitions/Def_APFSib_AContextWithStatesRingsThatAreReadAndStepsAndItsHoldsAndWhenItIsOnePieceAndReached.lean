/-
name: APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
title: A context with states rings that are read and steps and its holds and when it is one piece and reached
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: sgn, net, KeepsNets, allOn, offAt, Context, Context.run, Alike, IsHold, holdsIn, OnePiece, Reached, Enough, turned, There, ThereEv, fragmentA, changesA, soundA, Beside, TheEnds. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RunsWhoseExchangesAreInAGivenGroupOfRingMovesAndWhatItIsThatNoRingIsStuck
import Definitions.Def_APFSib_TwoMembersOfOneContextTogetherWithAllowedRunsAlone
import Theorems.Thm_APFSib_The_results_on_held_rings_need_no_two_rings_swapped_alone_but_only_that_no_ring_is_stuck_and_at_two_rings_that_asks_for_the_swap_itself
import Theorems.Thm_APFSib_The_two_members_of_one_context_compose_as_the_tree_has_it_with_allowed_runs_alone_when_no_ring_of_either_is_stuck

set_option autoImplicit false

namespace APFSib.EveryContext

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant hiding IsLoop loop_iff

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled

open APFBuilder.AddedUp

open APFSib.FewerMoves (run_form near_eq runNum_app runNum_flat whole_number_matrices)

open scoped ComplexOrder

variable {n : ℕ}

/-- a mark counts one, no mark counts one the other way -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- What a family leaves at one output, once each mark beside its reverse is gone. -/
def net (L : List (Outs n)) (i : Fin n × Bool) : ℤ := (L.map fun o => sgn (o i)).sum

/-- A step does not tell families apart that leave the same everywhere: done to each member, it leaves the same everywhere again. -/
def KeepsNets (f : Outs n → Outs n) : Prop :=
  ∀ P P' : List (Outs n), (∀ i, net P i = net P' i) → ∀ i, net (P.map f) i = net (P'.map f) i

def allOn : Outs n := fun _ => true

def offAt (p : Fin n × Bool) : Outs n := fun i => decide (i ≠ p)

/-- **A context, whatever it is made of:** states, `n` rings that are read, every reading met, and steps. -/
structure Context (n : ℕ) where
  X : Type
  reads : X → Outs n
  every : ∀ o, ∃ x, reads x = o
  Step : Type
  does : Step → X → X

variable (F : Context n)

/-- a run of its steps, first done first -/
def Context.run (u : List F.Step) (x : F.X) : F.X := u.foldl (fun y s => F.does s y) x

/-- two families read alike: at every output they leave the same, marks added up and each beside its reverse gone -/
def Alike (P P' : List F.X) : Prop := ∀ i, net (P.map F.reads) i = net (P'.map F.reads) i

/-- **A hold of a context:** what is done neither joins nor parts families that read alike, and goes with the common knock. -/
structure IsHold (f : F.X → F.X) : Prop where
  neither : ∀ P P' : List F.X, Alike F P P' ↔ Alike F (P.map f) (P'.map f)
  knock : ∀ x y, F.reads y = cknock (F.reads x) → F.reads (f y) = cknock (F.reads (f x))

/-- **What a context's holds come to:** the runs of K2 that some run of its own steps does, as a hold. -/
def holdsIn : Set (List (RMove n)) := {w | ∃ u : List F.Step, IsHold F (F.run u) ∧ ∀ x, F.reads (F.run u x) = doneTo (holdsOf w) (F.reads x)}

/-- **One piece:** what every hold leaves as it is, is only a number -/
def OnePiece (A : Set (List (RMove n))) : Prop := ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ w ∈ A, ract w * M = M * ract w) → ∃ c : ℂ, M = c • 1

/-- **Nothing at rest among the readings:** from the start any reading can be reached -/
def Reached (A : Set (List (RMove n))) : Prop := ∀ o : Outs n, ∃ w ∈ A, doneTo (holdsOf w) (fun _ => true) = o

/-- **Enough holds:** some number of times over, any run at all is a merge of holds that are there -/
def Enough (A : Set (List (RMove n))) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ Z : Matrix (Fin n) (Fin n) GaussianInt, ∃ S : List (List (RMove n)), (∀ w ∈ S, w ∈ A) ∧ runNum S = (k : ℂ) • Z.map GaussianInt.toComplex

/-- the matrix of a rearrangement with each ring turned so many quarters -/
noncomputable def turned (p : Equiv.Perm (Fin n) × (Fin n → Fin 4)) : Matrix (Fin n) (Fin n) ℂ := diagonal (fun a => Complex.I ^ ((p.2 a : Fin 4) : ℕ)) * P p.1

def There (A : Set (List (RMove n))) (S : List (List (RMove n))) : Prop := ∀ w ∈ S, w ∈ A

def ThereEv (A : Set (List (RMove n))) (E : Event n) : Prop := ∀ S ∈ E, There A S

variable {A : Set (List (RMove n))} {k : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

variable (A) in
/-- the fragment whose questions and measurements are made of allowed runs -/
noncomputable def fragmentA : APFTarget.Fragment where
  St := Kept n
  Ef := {q : Question eps T // ThereEv A q.E}
  Ms := {M : Asked eps T // ∀ o, ThereEv A (M.E o)}
  Out M := Fin M.1.k
  outFin _ := inferInstance
  effectOf M o := ⟨(fragment eps heps T hT).effectOf M.1 o, M.2 o⟩
  weight F q := share eps T q.1.N q.1.L q.1.E F.1

variable (A) in
/-- its changes, made of allowed runs -/
noncomputable def changesA : APFTarget.Processes (fragmentA A eps heps T hT) where
  Pr := {p : Change eps T // ThereEv A p.E}
  act p := (changes eps heps T hT).act p.1

variable (A) in
noncomputable def soundA : APFTarget.SoundRep (fragmentA A eps heps T hT) where
  n := n
  ρ := (sound eps heps T hT).ρ
  e q := (sound eps heps T hT).e q.1
  effects_pos q := (sound eps heps T hT).effects_pos q.1
  states_density := (sound eps heps T hT).states_density
  meas_sum M := (sound eps heps T hT).meas_sum M.1
  weight_trace F q := (sound eps heps T hT).weight_trace F q.1

/-- what a member can do by itself it can do beside another -/
structure Beside {m : ℕ} (A : Set (List (RMove m))) (B : Set (List (RMove n))) (C : Set (List (RMove (m * n)))) : Prop where
  first : ∀ w ∈ A, firstRun n w ∈ C
  second : ∀ w ∈ B, secondRun m w ∈ C
  app : ∀ w ∈ C, ∀ w' ∈ C, w ++ w' ∈ C

/-- **The ends on a context, with its own holds and no others:** each place where K2, K3 on one context, K5, the closing theorem on one context, or the
ends on numbers, forms and tallies ask for a run. What K4 and the closing theorem ask of two members is above -/
structure TheEnds (A : Set (List (RMove n))) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) : Prop where
  /-- K2: the merged runs are all the matrices -/
  every_matrix : Submodule.span ℝ (ract '' A) = ⊤
  /-- K2 and K5: every reading is prepared from the seat by a hold -/
  every_reading : Reached A
  /-- K1 on tallies: what the holds prepare from any one ring is everything -/
  every_class : ∀ r : Fin n, Submodule.span ℝ (APFSib.K1OnTallies.classT r '' A) = ⊤
  /-- K2 on numbers: some whole number times any whole-number matrix is a merge of holds -/
  every_number : ∃ k, Enough A k
  /-- K2: a sum is nought exactly when it is made of families no question tells apart -/
  nothing_more : ∀ X ∈ Submodule.span ℝ (run '' A), mat n X = 0 ↔
    X ∈ Submodule.span ℝ {Y | ∃ S S' : List (List (RMove n)), There A S ∧ There A S' ∧ StrongEq eps T S S' ∧ Y = fam S - fam S'}
  /-- K2: every self-adjoint matrix is made of single runs' effects -/
  every_effect : ∀ B : Matrix (Fin n) (Fin n) ℂ, Bᴴ = B → B ∈ Submodule.span ℝ ((fun w : List (RMove n) => effectAt 1 [w]) '' A)
  /-- K2: the same in every context there is, is the same -/
  the_same : ∀ S S' : List (List (RMove n)),
    (∀ V Un, There A V → There A Un → ∀ E P : List (Outs n), runScore eps T E (through V S Un) P = runScore eps T E (through V S' Un) P) ↔ StrongEq eps T S S'
  /-- one number, one form, and the places: what its own questions do not tell apart, no question does -/
  told_apart : ∀ P P' : List (Outs n), (∀ w ∈ A, paidAt eps T 1 P [w] = paidAt eps T 1 P' [w]) →
    ∀ (B : List (List (RMove n))) (L : ℕ) (S : List (List (RMove n))), paidAt eps T L (endsAfter B P) S = paidAt eps T L (endsAfter B P') S
  /-- K3: every turn a loop makes, a loop of its own holds makes -/
  every_turn : ∀ (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∃ L' S', There A S' ∧ LoopNum L' S' ∧ turnOf L' S' = turnOf L S
  /-- K5: every question is a question of its own holds, with the same share of whole bills on every state -/
  every_question : ∀ q : Question eps T, ∃ q' : Question eps T, ThereEv A q'.E ∧ (∀ F : Kept n, share eps T q'.N q'.L q'.E F.1 = share eps T q.N q.L q.E F.1) ∧
    actOf q'.N q'.L q'.E = actOf q.N q.L q.E
  /-- and every change a change of its own holds, the same on every state -/
  every_change : ∀ p : Change eps T, ∃ p' : Change eps T, ThereEv A p'.E ∧ ∀ F : Kept n, rho (endsKept p'.E F.1) = rho (endsKept p.E F.1)
  /-- the closing theorem: the sound form, the far end as ruled, and every channel -/
  sound_form : APFTarget.ComplexSoundTarget (fragmentA A eps heps T hT) (Matrix (Fin n) (Fin n) ℂ)
  far_end : APFTarget.StrongTargetAsRuled (fragmentA A eps heps T hT) (changesA A eps heps T hT)
  every_channel : ∀ {r : ℕ} (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ p : Change eps T, ThereEv A p.E ∧ ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε

end APFSib.EveryContext
