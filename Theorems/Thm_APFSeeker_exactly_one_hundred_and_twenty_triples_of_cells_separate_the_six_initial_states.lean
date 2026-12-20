/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_exactly_one_hundred_and_twenty_triples_of_cells_separate_the_six_initial_states
title: Exactly one hundred and twenty triples of cells separate the six initial states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: Exactly one hundred and twenty triples of cells separate the six initial states. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_MovesAndProbesOnTheCompletePaidFinish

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

theorem complete (t : Triple) : t ∈ triples ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  obtain ⟨i,j,k⟩ := t
  simp [triples]

theorem separates (t : Triple) : good t = true ↔ Function.Injective (three t) := by
  simp only [good,decide_eq_true_eq]
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange 6)]
  simp [Function.Injective]

theorem distinct : triples.Nodup := by
  unfold triples
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.nodup_flatMap.mpr
    constructor
    · intro j _
      apply List.Nodup.map
      · exact fun _ _ h => congrArg (fun u : Triple => u.2.2) h
      · exact (List.nodup_finRange 18).filter _
    · apply ((List.nodup_finRange 18).filter _).pairwise_of_forall_ne
      intro j _ k _ ne
      apply List.disjoint_iff_ne.mpr
      intro x hx y hy eq
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg (fun u : Triple => u.2.1) eq)
  · apply (List.nodup_finRange 18).pairwise_of_forall_ne
    intro j _ k _ ne
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy eq
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg (fun u : Triple => u.1) eq)

theorem tally : triples.length = 816 ∧ (triples.filter good).length = 120 := by
  decide +kernel

theorem impossible (f : Fin 6 → Bool × Bool) : ¬ Function.Injective f := by
  intro h
  have le := Fintype.card_le_of_injective f h
  simp at le

theorem pooled (i : Fin 6) :
    total (six i) = ![8,6,6,8,6,6] i ∧
    bits (six i) = ![(true,false,false),(false,true,true),(false,true,false),
      (true,true,true),(false,false,true),(false,false,false)] i := by
  revert i
  decide +kernel

end Seeker.Probes310
