/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_outside_the_aligned_sector_the_same_three_answers_can_miss_a_paid_difference
title: Outside the aligned sector the same three answers can miss a paid difference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: Outside the aligned sector the same three answers can miss a paid difference. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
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

private theorem direct (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    (z : Headings) : valid C hr (start site e m)
    ((setWord94 (state z.1) (state z.2)).append sameWord.val.2) z := by
  obtain ⟨go,cost⟩ := setMemory94 (state z.1) (state z.2) (start site e m)
  obtain ⟨_,_,_,_,_,ex,_,met,price,_⟩ :=
    Service097.serves97 C hc hr e m (mem z) _ go cost
  exact ⟨ex,price,met⟩

private theorem apart {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {s : Room}
    {w v : LocalWord} {z y : Headings} (h : valid C hr s w z) (g : valid C hr s v y)
    (split : showAt z 17 = false ∧ showAt y 17 = true)
    (eq : ∀ j : Cell, j = 0 ∨ j = 4 ∨ j = 13 → showAt z j = showAt y j) :
    (∀ j : Cell, j = 0 ∨ j = 4 ∨ j = 13 → (paid C s w (offer j) ↔ paid C s v (offer j))) ∧
    ¬ paid C s w (offer 17) ∧ paid C s v (offer 17) ∧ paid C s w ≠ paid C s v := by
  have no : ¬ paid C s w (offer 17) := fun t =>
    Bool.false_ne_true (split.1.symm.trans ((answer hc h 17).2.2.1.mp t))
  have yes := (answer hc g 17).2.2.1.mpr split.2
  refine ⟨?_,no,yes,fun he => no ((congrFun he (offer 17)).mpr yes)⟩
  intro j hj
  rw [(answer hc h j).2.2.1,(answer hc g j).2.2.1,eq j hj]

theorem scope (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory) :
    let s := start site e m
    let w := (setWord94 (state a) (state a)).append sameWord.val.2
    let v := (setWord94 (state a) (state d)).append sameWord.val.2
    valid C hr s w (a,a) ∧ valid C hr s v (a,d) ∧
    InClass C gTwo s ⟨gTwo,w⟩ ∧ InClass C gTwo s ⟨gTwo,v⟩ ∧
    (∀ ε, bill86 ε w = 3*ε ∧ bill86 ε v = 3*ε) ∧
    (¬ aligned (a,d)) ∧ bits (a,a) = bits (a,d) ∧
    (∀ j : Cell, j = 0 ∨ j = 4 ∨ j = 13 → (paid C s w (offer j) ↔ paid C s v (offer j))) ∧
    ¬ paid C s w (offer 17) ∧ paid C s v (offer 17) ∧ paid C s w ≠ paid C s v := by
  intro s w v
  have h := direct C hc hr e m (a,a)
  have g := direct C hc hr e m (a,d)
  obtain ⟨ad,bill,_⟩ := priceThree hc h
  obtain ⟨ad',bill',_⟩ := priceThree hc g
  exact ⟨h,g,ad,ad',fun ε => ⟨bill ε,bill' ε⟩,by unfold aligned; decide +kernel,
    by decide +kernel,apart hc h g (by decide +kernel) (by decide +kernel)⟩

end Seeker.Probes310
