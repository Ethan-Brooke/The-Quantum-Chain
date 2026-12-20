/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_one_native_wire_exchanges_the_two_halves_of_either_actual_modulator_and_is_its_own_inverse
title: The fixed mark permutation implements Sib's exchange with a literal raw inverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The fixed mark permutation implements Sib's exchange with a literal raw inverse. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoE4HalvesAndTheirTwoHeldOutputRings

set_option autoImplicit false

namespace Seeker.Persistence309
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

open APFMark.Inside APFSib.TwoModulators APFPaper5.K1.SideAndRing

theorem diagram (l r : Bool) :
    perm l r 0 = 0 ∧ perm l r 9 = 9 ∧
    (∀ i : Fin 8, (perm l r ⟨1+i.val,by omega⟩).val =
      1 + (if l then halfTurnRenaming i else i).val) ∧
    (∀ i : Fin 8, (perm l r ⟨10+i.val,by omega⟩).val =
      10 + (if r then halfTurnRenaming i else i).val) ∧
    (∀ j, perm l r (perm l r j) = j) := by
  cases l <;> cases r <;> decide +kernel

theorem wiring (g : Bool) (q : Fin 8 → Bool) :
    eightStep g (q ∘ halfTurnRenaming) = eightStep g q ∘ halfTurnRenaming ∧
    (eightStep g q = q →
      settle eightStep (!(!g)) 4 (settle eightStep (!g) 4 q) = q ∘ halfTurnRenaming) := by
  rw [Bool.not_not]
  exact ⟨the_half_turn_renaming_keeps_E4s_wiring g q,two_knocks_from_a_held_state_of_E4_reach_it_renamed g q⟩

theorem onRing (x : D) :
    held (state x) ∧ knock (knock (state x)) = state (rev x) ∧
    (state (rev x)).1 = (state x).1 ∧
    (state (rev x)).2 = (state x).2 ∘ halfTurnRenaming := by
  have fact := RingTest.stateFacts x
  refine ⟨fact.1,?_,?_,?_⟩
  · rw [fact.2.2,(RingTest.stateFacts (J x)).2.2]
    obtain ⟨i,j⟩ := x
    rfl
  · obtain ⟨i,j⟩ := x
    cases i <;> cases j <;> rfl
  · obtain ⟨i,j⟩ := x
    funext k
    cases i <;> cases j <;> fin_cases k <;> rfl

theorem permutation (l r : Bool) (m : Memory) :
    runWire _ (half l r) m = (m.1,fun j => m.2 (perm l r j)) := by
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext j
    change drawCell _ m (.var (2 + (perm l r j).val)) = m.2 (perm l r j)
    generalize perm l r j = k
    fin_cases k <;> rfl

theorem inverse (l r : Bool) (m : Memory) :
    runWire _ (half l r) (runWire _ (half l r) m) = m := by
  rw [permutation,permutation]
  refine Prod.ext rfl ?_
  funext j
  exact congrArg m.2 ((diagram l r).2.2.2.2 j)

theorem reversible (l r : Bool) (s : Room) :
    Executes step ((move l r).append (move l r)) s s ∧
    charge (move l r) ⊆ keys := by
  constructor
  · apply (executes_append step _ _ _ _).mpr
    exact ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,_,⟨trivial,rfl⟩,Prod.ext rfl (inverse l r s.2)⟩
  · change keptFrag gTwo gTwo gTwo (wire97 _) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Seeker.Dispatch.wireCost _

end Seeker.Persistence309
