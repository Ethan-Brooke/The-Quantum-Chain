/-
name: APFAuditor_OneRingsKnockTheNoughtJointAndThePairOfSignsReadAgainstAReferenceRing
title: One ring's knock, the nought joint, and the pair of signs read against a reference ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (275), Closet branch auditor/275-6d639fbe, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. one: the knock of one ring. nilJ: the joint that is nought. z, code, value: a side as a sign, a ring's two signs in the first
    heading, and the pair of two such. withReference: that pair, read off three rings against the first.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Definitions.Def_APFSib_WhereTheOccupantOfTheWorldOfHeldRingsSitsWhatItCarriesAndItsWholeProtocol
import Theorems.Thm_APFSib_the_world_of_held_rings_meets_B06s_nine_sentences_with_an_occupant_that_draws_every_listed_output_in_any_context_of_two_rings_or_more

set_option autoImplicit false

namespace APFAuditor.Home275

open APFPaper6.TurnRule3 APFPaper6.TwoWays

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld

/-- The generator in the sign convention of the original common knock. -/
def one {n : ℕ} (r : Fin n) (x : Outs n) : Outs n :=
  fun p => if p.1 = r then cknock x p else x p

def nilJ : Joint2 := (⟨0,0,0,0⟩,⟨0,0,0,0⟩)

/-- A separate realization on three supplied rings. The first ring fixes
the reference. Read two signed coordinates in the first heading of each way. -/
def z (b : Bool) : ℤ := if b then -1 else 1

def code (x : Outs 2) (i : Fin 2) : Num4 :=
  ⟨z (x (i,false)),z (x (i,true)),0,0⟩

def value (x : Outs 2) := pairOf (code x 0) (code x 1)

def withReference (x : Outs 3) := value (readAgainst x)

end APFAuditor.Home275
