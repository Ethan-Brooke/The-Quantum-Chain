/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_rotating_the_members_together_is_weaker_here_than_rotating_their_sum
title: Even common rephasing of the presented members leaves an extra possible axis reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: Even common rephasing of the presented members leaves an extra possible axis reading. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_common_half_turn_and_one_axis_comparison_are_exactly_what_is_needed_for_all_paid_futures
import Definitions.Def_APFSeeker_OneCommonUnitForTheTwoPresentedMembers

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

private theorem sumPair (x y : D) (p : Bool) :
    sum97 x y = entry97 x y p + entry97 x y (!p) := by
  rw [←total97,members97,List.sum_cons,List.sum_singleton]
  cases p
  · rfl
  · exact add_comm _ _

private theorem axisCheck (x y u v : D) (p : Bool)
    (g : group97 x = group97 u) (t : group97 x = false ∨ y = v)
    (h : entry97 x y false 0 * sum97 u v 1 = entry97 u v p 0 * sum97 x y 1) :
    code x y = code u v := by
  rcases t with h0|rfl
  · have split : ∀ i : D, group97 i = false → i = b ∨ i = d := by decide +kernel
    have h1 := g.symm.trans h0
    clear g
    rcases split x h0 with rfl|rfl <;> rcases split u h1 with rfl|rfl <;>
      clear h0 h1 <;> revert h <;> decide +kernel +revert
  · simp only [code,bits97,g]

theorem sharedTurn (x y u v : D) (h : together x y u v) : code x y = code u v := by
  obtain ⟨k,p,first,second⟩ := h
  have sum : (k : GaussianInt) • sum97 x y = sum97 u v := by
    rw [sumPair x y false,sumPair u v p,smul_add,first]
    exact congrArg (entry97 u v p + ·) second
  have j : joint97 u v = joint97 x y := by
    apply (jtSum_eq_iff _ _).mpr
    refine ⟨k,?_⟩
    rw [total97,total97]
    funext i
    rw [units_smul_apply]
    exact congrFun sum i
  obtain ⟨g,t⟩ := (phaseClass97 ..).mp j.symm
  apply axisCheck x y u v p g t
  rw [←sum,←first]
  change _ * ((k : GaussianInt) * _) = ((k : GaussianInt) * _) * _
  ring

theorem noSharedTurn : ¬ together b a b b := by
  intro h
  exact (by decide +kernel : code b a ≠ code b b) (sharedTurn _ _ _ _ h)

theorem jointCriterion {α : Type} {F : D → D → α}
    (recover : ∀ x y u v, F x y = F u v → joint97 x y = joint97 u v)
    (loss : companions F) :
    descends F ↔ (∀ x y u v, together x y u v → F x y = F u v) ∧ F b a = F b b := by
  constructor
  · intro h
    exact ⟨fun x y u v t => h x y u v (jointOfCode _ _ _ _ (sharedTurn _ _ _ _ t)),
      ((classification recover loss).mp h).2⟩
  · rintro ⟨all,tested⟩
    apply (classification recover loss).mpr
    refine ⟨?_,tested⟩
    intro x y g
    apply all
    refine ⟨-1,false,?_,?_⟩
    · simpa using (negatives x y g false).symm
    · simpa using (negatives x y g true).symm

end Seeker.Persistence308
