/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_the_sign_returned_by_either_recorder_has_a_representative_with_the_second_input_at_rest
title: The actual first recording returns a canonical representative and an exact equality test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: The actual first recording returns a canonical representative and an exact equality test.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_OneContinuationForEachRemainingSignAfterAnyFirstPair

set_option autoImplicit false

namespace Seeker.Factor236

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235

theorem firstCode (m : Bool) (s : Room) :
    code (finish m s) = again m (signAt s 0) (signAt s 1) := by
  apply Keep233.injective
  rw [correct,valueStored,unpackRight]
  rfl

theorem reduceSame (m : Bool) (a b : Signs) :
    result m a b = result m (reducePair m a b) origin := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases m <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem equalCode {m : Bool} {a b d e : Signs} (h : result m a b = result m d e) :
    reducePair m a b = reducePair m d e :=
  congrArg (fun z => fromCode m (unpack z)) h

theorem throughOne {m : Bool} {T : Question} (k : ties (result m) T) (a b c : Signs) :
    T a b c = T (reducePair m a b) origin c :=
  k _ _ _ _ _ (reduceSame m a b)

theorem atOrigin {m : Bool} {T : Question} (k : triangle (result m) T) (a b c : Signs) :
    T a b c = T (reducePair m (reducePair m a b) c) origin origin :=
  (throughOne k.1 a b c).trans (throughOne k.2.1 (reducePair m a b) c origin)

theorem bandOf (m : Bool) (a b : Signs) :
    band (reducePair m a b) = (band a == band b) := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases m <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem bandThree (m : Bool) (a b c : Signs) :
    band (reducePair m (reducePair m a b) c) = evenTest a b c := by
  simp only [evenTest,total,bandOf]

theorem pairParity {a b d e : Signs} {m : Bool} (eq : result m a b = result m d e) :
    (band a == band b) = (band d == band e) := by
  rw [← bandOf m,← bandOf m,equalCode eq]

end Seeker.Factor236
