/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_minimality_holds_even_when_a_predictor_is_asked_only_for_paid_word_admission
title: Minimality holds even when a predictor is asked only for paid word admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: Minimality holds even when a predictor is asked only for paid word admission. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_predictors_answer_every_paid_continuation_of_the_original_full_service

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

theorem faithful (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory) :
    Function.Injective (menu C) := by
  have reach (u : Code) : ∃ w : LocalWord, valid C hr (start site e m) w (decode u) := by
    obtain ⟨p,k,h⟩ := everyCode u
    have g := advance hc (beginAt C hc hr e m p) [k]
    rw [← h]
    exact ⟨_,g⟩
  intro u v h
  obtain ⟨w,g⟩ := reach u
  obtain ⟨v',f⟩ := reach v
  have g' := (decoded u).2
  have f' := (decoded v).2
  have he : paid C (start site e m) w = paid C (start site e m) v' := by
    rw [predicted hc g g',predicted hc f f',(decoded u).1,(decoded v).1,h]
  exact (decoded u).1.symm.trans (((threeIff hc g f g' f').1.mp he).trans (decoded v).1)

theorem minimalCommon (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    {X : Type} [Finite X] (act : Bool → X → X) (read : X → WordFrom Fr gTwo → Prop)
    (f : Headings → X) (h : ∀ (l : List Bool) (p : Headings),
    read (run act l (f p)) =
      paid C (start site e m) (extend (word p) (l.map fun t => (t,t)))) :
    6 ≤ Nat.card X := by
  apply sixMinimum act (Function.invFun (menu C) ∘ read) f
  intro l p
  rw [Function.comp_apply,h,common C hc hr,sixPredicts]
  exact Function.leftInverse_invFun (faithful C hc hr e m) _

theorem minimalIndependent (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    {X : Type} [Finite X] (act : D → X → X) (read : X → WordFrom Fr gTwo → Prop)
    (f : Headings → X) (h : ∀ (l : List D) (p : Headings),
    read (run act l (f p)) = paid C (start site e m) (extend (word p) l)) :
    8 ≤ Nat.card X := by
  apply eightMinimum act (Function.invFun (menu C) ∘ read) f
  intro l p
  rw [Function.comp_apply,h,predictsEveryPaidWord C hc hr]
  exact (Function.leftInverse_invFun (faithful C hc hr e m) _).trans (bitsRun l (viewAt p))

end Seeker.Probes310
