/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_TheTwoFifthTickFlanksAndTheirSharesOfTheOriginalHomeWrite
title: The positive home write as a contribution from each fifth tick split
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: The positive home write as a contribution from each fifth tick split. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_write_forgets_the_neighboring_pair_on_the_same_three_address_service

set_option autoImplicit false

namespace Seeker.Neighbors199

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField tickSecond zeroJ)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFSib.Undoing (Raw famSum splitA splitB)
open APFSib.Links (trueFrom)

def west : V3 := ⟨-1,0,0⟩

noncomputable def flank (b : Bool) (p : V3) (f : Num4 → Num4) :=
  arrival (four b).1.2 2 p f

def towardHome (l r : Joint2) : Joint2 :=
  TwoWaysGrid.gainPair false
    (trueFrom (MarkWorld.relay l.1) (MarkWorld.relay r.1),
     trueFrom (MarkWorld.relay l.2) (MarkWorld.relay r.2))

noncomputable def share (b : Bool) (f : Num4 → Num4) : Joint2 :=
  towardHome (flank b west f) (flank b light f)

def piece (n : ℤ) : Joint2 := (⟨0,0,n,-2⟩,⟨n,2,0,0⟩)

def provided (b : Bool) (p : V3) (j : Joint2) : Prop :=
  j = flank b p splitA ∨ j = flank b p splitB

def counted (b : Bool) (j : Joint2) : Prop :=
  j = share b splitA ∨ j = share b splitB

end Seeker.Neighbors199
