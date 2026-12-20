/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_the_same_profile_reversible_wire_splits_equal_joint_numbers_on_the_relation_packing
title: The same profile reversible wire splits equal joint numbers on the relation packing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: The same profile reversible wire splits equal joint numbers on the relation packing. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_reversible_zero_key_wire_moves_the_two_relation_finishes_to_two_literal_targets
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

open APFOriented

theorem experimentRuns (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x : D) (hx : group97 x = false) :
    let s := start site e m
    let w := experiment x
    let z := flatFinish (relationMemory a (outPair x))
    Executes step w s z ∧ satisfies C hr z ∧ InClass C gTwo s ⟨gTwo,w⟩ ∧
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (∀ q : WordFrom Fr gTwo, paid C s w q ↔ (∃ t, Executes step q.2 z t) ∧
      calibration gTwo (keys ∪ resource gTwo q) ≤ cap C gTwo) ∧
    paid C s w = paid C s (relationHistory a (outPair x)) := by
  intro s w z
  obtain ⟨_,_,_,_,_,pre,_,_,cost,_⟩ := signWhole C hc hr e m x a
  obtain ⟨_,_,_,_,_,other,_,met,price,_⟩ := signWhole C hc hr e m a (outPair x)
  have go := ((physicalFlip C hr).2.2 (flatFinish (relationMemory x a))).1
  rw [commuteFinish,relabel x hx] at go
  have full : Executes step w s z := (executes_append step _ _ _ _).mpr ⟨_,pre,go⟩
  have pr : charge w = keys := by
    dsimp only [w,experiment]
    rw [charge_append,cost,zeroKeys,Finset.union_empty]
  refine ⟨full,met,⟨⟨_,full⟩,?_⟩,pr,Service097.priced97 _ pr,
    fun q => spent full pr q.1 q.2,?_⟩
  · change calibration gTwo (charge w) ≤ cap C gTwo
    rw [pr]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · funext q
    exact congrFun (congrFun (sameEnd full other pr price) q.1) q.2

theorem splitNumber :
    omult oppN (tallyN (testedAt97 b a)) = omult oppN (tallyN (testedAt97 d a)) ∧
    sum97 b a = sum97 d a ∧ joint97 b a = joint97 d a ∧
    sum97 a b ≠ sum97 a a ∧ joint97 a b ≠ joint97 a a ∧
    omult oppN (tallyN (testedAt97 a b)) ≠ omult oppN (tallyN (testedAt97 a a)) := by
  have h : sum97 a b ≠ sum97 a a := by decide +kernel
  refine ⟨sameMultiplicity.1,sameMultiplicity.2.1,sameMultiplicity.2.2.1,h,?_,?_⟩
  · intro he
    have bad := (phaseClass97 a b a a).mp he
    exact (by decide +kernel : ¬ (group97 a = group97 a ∧ (group97 a = false ∨ b = a))) bad
  · intro he
    have t := (one_number_exactly_when_one_oriented_multiplicity _ _).mpr he
    rw [(inputFamily false a b).2.2.2.2,(inputFamily false a a).2.2.2.2] at t
    exact h t

theorem sameMove (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory) :
    let s := start site e m
    paid C s (relationHistory b a) ≠ paid C s (relationHistory d a) ∧
    paid C s (experiment b) = paid C s (relationHistory a b) ∧
    paid C s (experiment d) = paid C s (relationHistory a a) ∧
    paid C s (experiment b) ≠ paid C s (experiment d) := by
  intro s
  have apart (x y u v : D) (h : relationCode x y ≠ relationCode u v) :
      paid C s (relationHistory x y) ≠ paid C s (relationHistory u v) := by
    intro he
    apply h
    apply (signProfile C hc hr e m x y u v).mp
    funext k q
    exact congrFun he ⟨k,q⟩
  have l : paid C s (experiment b) = paid C s (relationHistory a b) :=
    (experimentRuns C hc hr e m b rfl).2.2.2.2.2.2
  have r : paid C s (experiment d) = paid C s (relationHistory a a) :=
    (experimentRuns C hc hr e m d rfl).2.2.2.2.2.2
  exact ⟨apart _ _ _ _ (by decide +kernel),l,r,fun h =>
    apart a b a a (by decide +kernel) (l.symm.trans (h.trans r))⟩

theorem pinnedNumber (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x : D) (hx : group97 x = false) (u v : D)
    (h : paid C (start site e m) (experiment x) =
         paid C (start site e m) (relationHistory u v)) :
    sum97 u v = sum97 a (outPair x) := by
  have eq := h.symm.trans (experimentRuns C hc hr e m x hx).2.2.2.2.2.2
  have code := (signProfile C hc hr e m u v a (outPair x)).mp
    (funext fun k => funext fun q => congrFun eq ⟨k,q⟩)
  exact (by decide +kernel : ∀ i j k : D,
    relationCode i j = relationCode a (outPair k) → sum97 i j = sum97 a (outPair k)) u v x code

end Seeker.Probes310
