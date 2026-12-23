/-
name: APFSib_FormalSumsOfAMembersRunsDoneOnTheContextOneMembersRunsAfterTheOthersAndFamiliesTakenPairByPair
title: Formal sums of a member's runs done on the context, one member's runs after the other's, and families taken pair by pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K4 on the rebuilt occupant, Closet 6467fb5fa, 22 December 2026, on the author's word to him of 12:08, "We got k3. Let's roll on k4!";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. liftFirst, liftSecond: a formal sum of one member's runs, each done on the context.
 2. oneThenOther: a family of the second's runs and after each a family of the first's. pairs: two families of preparations, pair by pair.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Definitions.Def_APFSib_TwoMembersOfOneContextAPairAsOneReadingAndEachMembersStepsRunsAndReadoutsDoneAtEveryRingOfTheOther
import Theorems.Thm_APFSib_a_context_of_m_times_n_held_rings_read_as_two_members_each_steps_by_one_step_of_it_in_either_order_and_one_knock_of_either_is_its_one_knock

set_option autoImplicit false

namespace APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

open scoped Kronecker TensorProduct

variable {m n : ℕ}

/-- A formal sum of the first member's runs, each done on the context. -/
noncomputable def liftFirst (n : ℕ) : Formal m →ₐ[ℝ] Formal (m * n) :=
  MonoidAlgebra.lift ℝ _ _ (FreeMonoid.lift fun k => run (firstMove n k))

/-- A formal sum of the second member's runs, each done on the context. -/
noncomputable def liftSecond (m : ℕ) : Formal n →ₐ[ℝ] Formal (m * n) :=
  MonoidAlgebra.lift ℝ _ _ (FreeMonoid.lift fun k => run (secondMove m k))

/-- A family of the second member's runs, and after each a family of the first's. -/
def oneThenOther (S : List (List (RMove m))) (S' : List (List (RMove n))) : List (List (RMove (m * n))) :=
  S.flatMap fun w => S'.map fun w' => firstRun n w ++ secondRun m w'

/-- Two families of preparations, taken together pair by pair. -/
def pairs (F : List (Outs m)) (G : List (Outs n)) : List (Outs (m * n)) := F.flatMap fun a => G.map (across a)

end APFSib.K4OnTheOccupant
