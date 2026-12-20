/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_the_original_three_keys_cover_every_finite_sequence_of_output_half_turns
title: The original three keys cover every finite sequence of output half turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: The original three keys cover every finite sequence of output half turns. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_MovesAndProbesOnTheCompletePaidFinish
import Theorems.Thm_APFSeeker_three_fixed_cells_decode_every_aligned_pair_and_commute_with_both_independent_turns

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

theorem beginAt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    (p : Headings) : valid C hr (start site e m) (word p) (viewAt p) := by
  obtain ⟨_,_,_,_,_,go,_,task,price,_⟩ := exactService C hc hr e m p.1 p.2 false false
  exact ⟨go,price,task⟩


private theorem lists (m n : Memory) (h : m.1 = n.1) :
    (flatFinish m).2.1 = (flatFinish n).2.1 := by
  funext i
  obtain ⟨u,v⟩ := m
  obtain ⟨q,r⟩ := n
  change u = q at h
  subst q
  fin_cases i <;> rfl

theorem atCut (k : D) (z : Headings) :
    Executes step (move k.1 k.2) (cut z) (cut (spin k z)) := by
  have h := (permutation k.1 k.2 (mem z)).symm.trans (exactTurn z.1 z.2 k.1 k.2)
  have go : ∀ (m n : Memory), m.1 = n.1 →
      (fun j => m.2 (perm k.1 k.2 j)) = n.2 →
      Executes step (move k.1 k.2) (flatFinish m) (flatFinish n) := by
    intro m n hm hn
    have hj : (fun j => (flatFinish m).2.2 (perm k.1 k.2 j)) = (flatFinish n).2.2 := by
      funext j
      exact (Service097.off97 m _).trans ((congrFun hn j).trans (Service097.off97 n _).symm)
    have hmem : runWire _ (half k.1 k.2) (flatFinish m).2 = (flatFinish n).2 :=
      (permutation k.1 k.2 _).trans (Prod.ext (lists m n hm) hj)
    have hg : (flatFinish m).1 = (flatFinish n).1 := rfl
    exact ⟨_,⟨trivial,rfl⟩,Prod.ext hg hmem⟩
  exact go (mem z) (mem (spin k z)) rfl (congrArg Prod.snd h)

theorem advance {C : NNReal} (hc : 1 ≤ C) {hr : Respects C}
    {s : Room} {w : LocalWord} {z : Headings} (h : valid C hr s w z) (l : List D) :
    valid C hr s (extend w l) (run spin l z) := by
  induction l generalizing w z with
  | nil => exact h
  | cons k l ih =>
    refine ih (w := w.append (move k.1 k.2)) (z := spin k z) ?_
    refine ⟨(executes_append step _ _ _ _).2 ⟨_,h.1,atCut k z⟩,?_,?_⟩
    · rw [charge_append,h.2.1]
      exact Finset.union_eq_left.mpr (reversible k.1 k.2 (cut z)).2
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,task⟩ := Seeker.Pair083.occupied83 C hc hr false (mem (spin k z))
      exact task

end Seeker.Probes310
