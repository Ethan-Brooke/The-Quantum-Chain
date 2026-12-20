/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_a_common_half_turn_and_one_axis_comparison_are_exactly_what_is_needed_for_all_paid_futures
title: An exact finite test on arbitrary fully served preparations of the sixteen settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: An exact finite test on arbitrary fully served preparations of the sixteen settings. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_equal_oriented_multiplicities_and_disjoint_companions_allow_different_paid_futures

set_option autoImplicit false

namespace Seeker.Persistence308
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

open APFOriented

theorem classification {α : Type} {F : D → D → α}
    (recover : ∀ x y u v, F x y = F u v → joint97 x y = joint97 u v)
    (loss : companions F) :
    descends F ↔ opposite F ∧ F b a = F b b := by
  constructor
  · intro h
    have half : opposite F := by
      intro x y g
      apply h
      exact (phaseClass97 ..).mpr ⟨(by decide +kernel :
        ∀ i : D, group97 i = group97 (rev i)) x,Or.inl g⟩
    exact ⟨half,(lastComparison recover loss half).mp h⟩
  · rintro ⟨half,tested⟩
    exact (lastComparison recover loss half).mpr tested

/-- All words may depend on the initial setting. The starting room, service
context, tested family, task, spent keys and capacity are fixed across the test. -/
theorem criterion (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : Room) (w : D → D → LocalWord) (n : D → D → Memory)
    (served : ∀ x y, Executes step (w x y) s (flatFinish (n x y)) ∧
      satisfies C hr (flatFinish (n x y)) ∧ charge (w x y) = keys)
    (loss : companions (fun x y => flatFinish (n x y)))
    (recover : ∀ x y u v, paidFuture C s (w x y) = paidFuture C s (w u v) →
      joint97 x y = joint97 u v) :
    let F := fun x y => paidFuture C s (w x y)
    let agree := fun x y u v => ∀ l : Fin 18, value ((n x y).2 l) = value ((n u v).2 l)
    (descends F ↔ (∀ x y, group97 x = false → agree x y (rev x) (rev y)) ∧
      agree b a b b) ∧
    ((∀ x y, group97 x = false → agree x y (rev x) (rev y)) →
      ∀ x y u v, omult oppN (tallyN (testedAt97 x y)) =
        omult oppN (tallyN (testedAt97 u v)) → F x y = F u v) := by
  intro F agree
  have profiles (x y u v : D) : F x y = F u v ↔ agree x y u v := by
    obtain ⟨left,task,cost⟩ := served x y
    obtain ⟨right,met,price⟩ := served u v
    exact allFutures C hc hr left right cost price task met
  have forgotten : companions F := by
    intro x y
    obtain ⟨u,v,h,avoid⟩ := loss x y
    obtain ⟨left,_,cost⟩ := served x y
    obtain ⟨right,_,price⟩ := served u v
    change flatFinish (n x y) = flatFinish (n u v) at h
    rw [h] at left
    exact ⟨u,v,sameEnd left right cost price,avoid⟩
  have reverse : opposite F ↔ ∀ x y, group97 x = false → agree x y (rev x) (rev y) :=
    ⟨fun h x y g => (profiles ..).mp (h x y g),fun h x y g => (profiles ..).mpr (h x y g)⟩
  constructor
  · rw [classification recover forgotten,reverse,profiles b a b b]
  · intro half x y u v h
    have eq := (one_number_exactly_when_one_oriented_multiplicity _ _).mpr h
    rw [(inputFamily false x y).2.2.2.2,(inputFamily false u v).2.2.2.2] at eq
    exact literalIff.mpr (swapFirst recover forgotten (reverse.mpr half)) x y u v eq

end Seeker.Persistence308
