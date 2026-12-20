/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_a_shifted_window_can_be_supplied_but_cannot_be_loaded_from_the_same_prepared_trial
title: The same trial cannot retune the inlet even though either advance preparation serves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: The same trial cannot retune the inlet even though either advance preparation serves. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_shifted_and_unshifted_trials_share_the_exact_original_launch_writer_and_finish
import Theorems.Thm_APFSeeker_different_words_do_not_help_even_if_only_the_full_continuation_classes_are_required

set_option autoImplicit false

namespace Seeker.Loader244

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

open Seeker.Knock132 (afterMem)

theorem cannotSwitch (C : NNReal) (hc : 1 ≤ C) (m : Memory) (h : ∀ j, held (context89 m j))
    {s t : Room} (startEq : s = prior (initial (demand m))) (v : Word Fr gTwo gTwo) (e : Executes step v s t) :
    t.1.2 ≠ inlet (demand (afterMem 0 m)) ∧
    Return.cls C t ≠ Return.cls C (prior (initial (demand (afterMem 0 m)))) := by
  subst s
  exact ⟨alreadyEncoded m h rfl v e,
    noProfiles C hc m h (x := prior (initial (demand m))) (y := prior (initial (demand m)))
      (s := prior (initial (demand m))) rfl (Word.nil gTwo) v rfl e rfl⟩

theorem actual (C : NNReal) (hc : 1 ≤ C) (v : Word Fr gTwo gTwo) {t : Room}
    (e : Executes step v prepared t) :
    let m := (Return.settled prepared).2
    prepared = prior (initial (demand m)) ∧
    t.1.2 ≠ inlet (demand (afterMem 0 m)) ∧
    Return.cls C t ≠ Return.cls C (prior (initial (demand (afterMem 0 m)))) := by
  intro m
  have eq : baseMemory = m :=
    (equalMarks 0 (LoadedInlet.blank named83 (fun _ _ => zeroJ)) prepared rfl).1
  have a : prepared = prior (initial (demand m)) :=
    congrArg (fun z : Memory => prior (initial (demand z))) eq
  exact ⟨a,cannotSwitch C hc m (before 0 prepared).2.2.2.1 a v e⟩

theorem supplied (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let q := demand (afterMem 0 baseMemory)
    let s := prior (initial q)
    let y := CornerScalar.state (8,0) (initial q)
    let v := shiftLead.append Coupling.trial
    q = pairOf (native (sampled 0 s).2) (native (shiftedAt s).2) ∧
    Executes step shiftLead s y ∧ reaches C hr y ∧
    InClass C gTwo s ⟨gTwo,v⟩ ∧ history C hr s v (ready y) keys 3 := by
  intro q s y v
  have e : baseMemory = (Return.settled s).2 :=
    (equalMarks 0 (LoadedInlet.blank named83 (fun _ _ => zeroJ)) s rfl).1
  have matchQ : q = pairOf (native (sampled 0 s).2) (native (shiftedAt s).2) :=
    (congrArg (fun z : Memory => demand (afterMem 0 z)) e).trans (windows s).2.1.symm
  have h : ∀ j, held (context89 baseMemory j) :=
    (before 0 (LoadedInlet.blank named83 (fun _ _ => zeroJ))).2.2.2.1
  have ok : reaches C hr y := (scaled C hc hr q).mpr
    (nativeTrace 0 _ (Knock132.heldAfter 0 baseMemory h)).2
  obtain ⟨a,c⟩ := shiftLaunch C q
  exact ⟨matchQ,a,ok,full C hc hr s y shiftLead a c ok⟩

end Seeker.Loader244
