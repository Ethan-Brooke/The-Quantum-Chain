/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_the_two_predictors_answer_every_paid_continuation_of_the_original_full_service
title: The two predictors answer every paid continuation of the original full service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: The two predictors answer every paid continuation of the original full service. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_six_initial_classes_are_a_minimal_predictor_for_every_common_turn
import Theorems.Thm_APFSeeker_eight_states_are_necessary_and_sufficient_after_independent_output_turns
import Theorems.Thm_APFSeeker_the_original_three_keys_cover_every_finite_sequence_of_output_half_turns
import Theorems.Thm_APFSeeker_three_named_probe_answers_are_exactly_the_paid_residual_at_every_aligned_cut

set_option autoImplicit false

namespace Seeker.Probes310
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open Seeker.Persistence309
open APFSib.Predictor
open APFSib.OriginalResidual

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (p : Headings) (l : List D) :
    let s := start site e m
    let n := mem (viewAt p)
    let w := extend (word p) l
    let z := run spin l (viewAt p)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site e n) sameWord.val ∧
    step gTwo gTwo (writer site) (flatCut e n) (flatWrite n) ∧
    Executes step (pKeepTwo site).val.2 (flatWrite n) (flatFinish n) ∧
    valid C hr s (word p) (viewAt p) ∧ InClass C gTwo s ⟨gTwo,word p⟩ ∧
    valid C hr s w z ∧ InClass C gTwo s ⟨gTwo,w⟩ ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (∀ q : WordFrom Fr gTwo, paid C s w q ↔ (∃ t, Executes step q.2 (cut z) t) ∧
      calibration gTwo (keys ∪ resource gTwo q) ≤ cap C gTwo) ∧
    paid C s w = menu C (run codeStep l (showInput p)) := by
  intro s n w z
  obtain ⟨joint,member,ad,write,keep,_,orig,_⟩ := exactService C hc hr e m p.1 p.2 false false
  have h := beginAt C hc hr e m p
  have g := advance hc h l
  obtain ⟨done,cost,rest⟩ := priceThree hc g
  refine ⟨joint,member,ad,write,keep,h,orig,g,done,cost,rest,?_⟩
  have eq : run codeStep l (showInput p) = bits z := bitsRun l (viewAt p)
  exact (predicted hc g (alignedRun l _ (prepared p))).trans (congrArg (menu C) eq.symm)

theorem predictsEveryPaidWord (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (p : Headings) (l : List D) :
    paid C (start site e m) (extend (word p) l) =
      menu C (run codeStep l (showInput p)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := named C hc hr e m p l
  exact h

theorem common (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (p : Headings) (l : List Bool) :
    paid C (start site e m) (extend (word p) (l.map fun t => (t,t))) =
      menu C (sixRead (run sixStep l (compress p))) := by
  have go : ∀ q : Headings, run spin (l.map fun t => (t,t)) (viewAt q) =
      viewAt (run bothTurn l q) := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a b ih =>
      intro q
      change run spin _ (bothTurn a (viewAt q)) = viewAt (run bothTurn b (bothTurn a q))
      rw [← moves]
      exact ih _
  have h := advance hc (beginAt C hc hr e m p) (l.map fun t => (t,t))
  rw [go] at h
  rw [sixPredicts]
  exact predicted hc h (prepared _)

theorem fit (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    (p q : Headings) : SameFuture bothTurn showInput p q ↔
    paid C (start site e m) (word p) = paid C (start site e m) (word q) := by
  rw [precise,(threeIff hc (beginAt C hc hr e m p) (beginAt C hc hr e m q)
    (prepared p) (prepared q)).1]
  constructor
  · intro h
    exact congrArg bits ((represent p).symm.trans ((congrArg six h).trans (represent q)))
  · intro h
    exact congrArg number ((reconstruct _ (prepared p)).symm.trans
      ((congrArg decode h).trans (reconstruct _ (prepared q))))

end Seeker.Probes310
