/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFClosedWorld_ContinuationEndOnTheRingAFamilyOfRingsReadRingByRingAtMarks3And7AlongACommonFutureOfRestsAndKnocksAndB01ReadAsWritten
title: The families end on the ring read through continuations, as a candidate: a family of contexts of two
 rings, each ring read at marks 3 and 7 at every step of a common future of rests and knocks; and B01 read as
 written, two families with one admissible continuation profile, the members unordered
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. B01, as worded in FOUNDATION_INPUTS: "A physical object is its admissible continuation
 profile. Physical facts are fixed by that structure." Call 48 (this seat's NOTE of pass 439): which reading of
 B01 the families end uses, (a) through the counts or (b) as written. The author to this seat, 2026-12-07
 10:21 Pacific: "im leaning twards b - lets explore what that would do for us if we adopted it". A direction;
 not a ruling. Row 470 typed (b) on the family at a point (row 405); the chain's families end is on the ring
 (rows 415 and 460), so this carries (b) to the ring. The ring, its knock and `held` are K1's as typed
 (Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee); the family is row 414's.
status: DEFINITIONS for a CANDIDATE end. Nothing here replaces the chain's end; that is the author's.
statement: in words.
 1. pairOf z: a ring's two outputs, marks 3 and 7.
 2. ringTraj σ z t: the ring after t steps of the future σ; at each step it rests (false) or is knocked (true),
    the knock being K1's knock on the ring itself, not on its pair.
 3. famReadingRing fam σ t: at step t of the common future σ, each member's two rings as they then read, member
    by member.
 4. SameContinuationRing fam fam': at every step of every common future, the two families' members read alike
    as a collection (the order of the members is not read). This is B01 as written at the families end, with a
    family's continuation read member by member.
 5. ringPairs fam: each member's two rings as they read now.
note: Reading the continuation member by member is part of reading (b) as typed here and in row 470: it is a
 choice, and the candidate end depends on it. Were a family's continuation read only through what records of
 the whole family keep, and those records counts, the end would be (a)'s again. The common futures are rests
 and knocks of the whole family, as in row 466's place. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_AFamilyOnSpencerBrownsRingContextsOfTwoRingsTheWaysEachHoldsTheTallyTheyHoldTheirCountsAndAFieldOfThem

set_option autoImplicit false

namespace APFClosedWorld.ContinuationEndOnTheRing

open APFOne.FamilyOnTheRing

/-- A ring's two outputs, marks 3 and 7. -/
def pairOf (z : APFPaper5.K1.SideAndRing.St) : Bool × Bool := (z.2 3, z.2 7)

/-- The ring after `t` steps of the future `σ`: at each step it rests (`false`) or is knocked (`true`), by K1's
knock on the ring itself. -/
def ringTraj (σ : Nat → Bool) (z : APFPaper5.K1.SideAndRing.St) : Nat → APFPaper5.K1.SideAndRing.St
  | 0 => z
  | t + 1 => if σ t then APFPaper5.K1.SideAndRing.knock (ringTraj σ z t) else ringTraj σ z t

/-- The family's members as they read at step `t` of the common future `σ`, member by member. -/
def famReadingRing (fam : Family) (σ : Nat → Bool) (t : Nat) : List ((Bool × Bool) × (Bool × Bool)) :=
  fam.map fun c => (pairOf (ringTraj σ c.1 t), pairOf (ringTraj σ c.2 t))

/-- **B01 as written, at the families end on the ring**: two families have one admissible continuation profile
when, at every step of every common future, their members read alike as a collection. -/
def SameContinuationRing (fam fam' : Family) : Prop :=
  ∀ (σ : Nat → Bool) (t : Nat), (famReadingRing fam σ t).Perm (famReadingRing fam' σ t)

/-- Each member's two rings as they read now. -/
def ringPairs (fam : Family) : List ((Bool × Bool) × (Bool × Bool)) :=
  fam.map fun c => (pairOf c.1, pairOf c.2)

end APFClosedWorld.ContinuationEndOnTheRing
