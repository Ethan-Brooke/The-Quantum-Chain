/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheOwnerPairOfOriginalReceiverWordsAndTheirSeparateLedgers
title: A native word acting on one of two separately owned receiver rooms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33 and the two one-word cases of APFOne.PortExchange.LocalSchedule.run in the parked two-owner work.
status: Local execution on two copies of the original supplied world.
statement: Each relation executes one actual native word and preserves the other owner's entire room. The address set tags each owner's complete charge with its owner.
-/
import Definitions.Def_APFSeeker_TheSecondWayPrewriteReturnFromItsSeparatedPositiveSite
import Mathlib.Data.Finset.Sum

set_option autoImplicit false
open APFPaper1.Continuation APFOne
open APFOne.OccupiedFlight (charge)

namespace Seeker.OwnerPair130

abbrev Rooms := St gTwo × St gTwo

def left (w : Word Fr gTwo gTwo) (x y : Rooms) : Prop :=
  Executes step w x.1 y.1 ∧ y.2 = x.2

def right (w : Word Fr gTwo gTwo) (x y : Rooms) : Prop :=
  Executes step w x.2 y.2 ∧ y.1 = x.1

noncomputable def tagged {g h : Ctx} (v : Word Fr gTwo g) (w : Word Fr gTwo h) :
    Finset (Rec gTwo ⊕ Rec gTwo) :=
  (charge v).disjSum (charge w)

end Seeker.OwnerPair130
