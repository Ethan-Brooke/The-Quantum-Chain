/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_TheThreeOffersAtAReachedPairAndTheSixAndEightStateMachines
title: Three separate admission questions and the two alphabets of physical turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: Three separate admission questions and the two alphabets of physical turns. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_real_knocks_at_each_source_ring_leave_disjoint_companions_and_reverse_one_paid_test
import Theorems.Thm_APFSeeker_one_profile_distinction_survives_the_common_turn_and_a_moved_probe_reads_the_same_answer
import Theorems.Thm_APFSib_on_the_approved_B01_profile_the_predictors_states_are_residuals_one_object_is_one_profile_one_residual_stays_one_and_on_finitely_many_objects_no_merger_is_reversal
import Theorems.Thm_APFSib_the_minimal_predictor_is_unique_and_on_a_ring_with_local_turns_its_causal_states_are_the_strings_with_every_member_raw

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

/-- Ordered physical ring headings. An input is read after the chosen 309 routing. -/
abbrev Headings := D × D
abbrev Cell := Fin 18
abbrev Code := Bool × Bool × Bool
def mem (z : Headings) := canonical97 z.1 z.2
def cut (z : Headings) := flatFinish (mem z)
def showAt (z : Headings) (j : Cell) : Bool := bits94 (state z.1) (state z.2) j
def bits (z : Headings) : Code := (showAt z 0,showAt z 4,showAt z 13)
def viewAt (p : Headings) := pair p.1 p.2
def paid (C : NNReal) (s : Room) (w : LocalWord) :=
  residual step resource calibration (cap C) s w
def offer (j : Cell) : WordFrom Fr gTwo := ⟨gTwo,cellTest90 j⟩
def word (p : Headings) : LocalWord := trial p.1 p.2 false false

/-- Coordinates on the six initial readings. -/
def six : Fin 6 → Headings := ![(a,a),(b,b),(b,d),(c,c),(d,b),(d,d)]
def seed : Fin 6 → Headings := ![(a,a),(a,b),(b,a),(a,c),(d,a),(a,d)]
def number (z : Headings) : Fin 6 :=
  if z.1.1 then (if z.1.2 then 3 else if z.2.1 then 1 else 2)
  else if z.1.2 then (if z.2.1 then 4 else 5) else 0
def compress (p : Headings) : Fin 6 := number (viewAt p)

/-- The extra two configurations appear after turning just one output ring. -/
def unbit (g i : Bool) : D := (i, if g then i else !i)
def decode (u : Code) : Headings := (unbit u.1 u.2.1, unbit u.1 u.2.2)
def aligned (z : Headings) : Prop := group97 z.1 = group97 z.2
def spin (k : D) (z : Headings) : Headings := (turn k.1 z.1,turn k.2 z.2)
def bothTurn (t : Bool) (p : Headings) := spin (t,t) p
def codeStep (k : D) (u : Code) : Code :=
  (u.1, if k.1 then !u.2.1 else u.2.1, if k.2 then !u.2.2 else u.2.2)
def sixStep (t : Bool) (i : Fin 6) := number (bothTurn t (six i))
def sixRead (i : Fin 6) := bits (six i)
def showInput (p : Headings) := bits (viewAt p)

end Seeker.Probes310
