/-
APF Foundation Ledger — private research, Sib
name: APFSib_AJointOnTwoWaysSplitWithOneKnockATurnOnWayOneAndATestOfTheWays
title: A joint on two ways, split with one knock, a turn on way one, and a test of the ways
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 12:53): "Yes, inform the team then derive your missing part", on this seat's offer
 to type the target for a native run of record 235's relative test and ask the Seeker for it. Record 235 (way C).
 This seat's like-members packet (Closet 9a83bdb) and native-tests packet (Closet 4e50153).
status: definitions only. A target for a native run, not a native run.
statement: Supplied definitions.
 1. A joint on two ways: a joint for way 0 and a joint for way 1. (Read the same way with a control ring in place of
    the ways.)
 2. knockedSplit v: the joint v split equally onto the two ways, with way 1 knocked once: c v on way 0 and i c v on
    way 1, c = (1 + i)/2.
 3. turnOnWayOne F: the step F made on way 1 only.
 4. wayRead b N: the K2 reading of a test N of the ways, the joint left untouched.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheCoordinateTestThePhaseTestAMembersReadingOfYAndTheCrossedAndStraightSums

set_option autoImplicit false

namespace APFSib.RelativeTest

open Matrix Complex APFSib.SumsOfPairs

/-- 2. The joint split equally onto two ways, way 1 knocked once. -/
noncomputable def knockedSplit (v : J → ℂ) : Fin 2 → J → ℂ := ![c • v, (I * c) • v]

/-- 3. A step made on way 1 only. -/
def turnOnWayOne (F : (J → ℂ) → (J → ℂ)) (b : Fin 2 → J → ℂ) : Fin 2 → J → ℂ := ![b 0, F (b 1)]

/-- 4. The reading of a test of the ways, the joint left untouched. -/
def wayRead (b : Fin 2 → J → ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ p : J, ∑ a : Fin 2, ∑ a' : Fin 2, star (b a p) * N a a' * b a' p

end APFSib.RelativeTest
