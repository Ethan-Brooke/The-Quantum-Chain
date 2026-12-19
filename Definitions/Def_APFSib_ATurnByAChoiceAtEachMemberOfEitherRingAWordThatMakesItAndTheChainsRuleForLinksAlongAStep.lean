/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_ATurnByAChoiceAtEachMemberOfEitherRingAWordThatMakesItAndTheChainsRuleForLinksAlongAStep
title: A turn by a choice at each member of either ring, a word that makes it, and the chain's rule for links along a
 step
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 08:06: "Make it show the ret of the items - keep going until it's done",
 read as: close the four items the packet of 2026-12-18 left open. The chain's rule for links is
 APFSib.Links.turnLinks (Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace): a link turned by the count at the
 place ahead, less the count at its own place.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs here.
statement: in words.
 1. On the 27 November ring, a turn by a choice: each member chosen is turned over, and each link is turned over
    once for each end of it that is chosen.
 2. A word for a choice: a turn at member 0 if it is chosen, then at member 1, then at member 2.
 3. On the ring of quarter turns, a turn by a count at each member: each member advances by its count, and each
    link by the count at the member ahead of it less the count at the member behind it.
 4. A word for counts: member 0 turned its count of times, then member 1, then member 2.
 5. The chain's rule for links along any step of places: a link at a place is moved by the count at the place the
    step leads to, less the count at the place itself.
note: These name what the packet's theorems turn into words; nothing in them is assumed of the rings.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AMachineItsCausalStatesAndTheRingOfQuarterTurnsWithItsStrings

set_option autoImplicit false

namespace APFSib.OddEvenRing

open APFB06.ByTheTie.Ring

/-- 1. A turn by a choice at each member: chosen members turned over, each link turned over once for each chosen
end. -/
def turnBy (D : Fin 3 → Bool) (x : GS) : GS :=
  (fun j => xor (x.1 j) (D j), fun k => xor (x.2 k) (xor (D k) (D (k + 1))))

/-- 2. A word for a choice: a turn at each chosen member, in the order 0, 1, 2. -/
def wordFor (D : Fin 3 → Bool) : List (Fin 3) :=
  (if D 0 then [0] else []) ++ ((if D 1 then [1] else []) ++ (if D 2 then [2] else []))

end APFSib.OddEvenRing

namespace APFSib.QuarterTurnRing

/-- 3. A turn by a count at each member: the member advances by its count; link `k` by the count at member
`k + 1` less the count at member `k`. -/
def qturnBy (g : Fin 3 → ZMod 4) (x : QS) : QS :=
  (fun j => x.1 j + g j, fun k => x.2 k + g (k + 1) - g k)

/-- 4. A word for counts: member 0 turned its count of times, then member 1, then member 2. -/
def qwordFor (g : Fin 3 → ZMod 4) : List (Fin 3) :=
  List.replicate (g 0).val 0 ++ (List.replicate (g 1).val 1 ++ List.replicate (g 2).val 2)

end APFSib.QuarterTurnRing

namespace APFSib.ChainRule

/-- 5. The chain's rule for links along a step of places: the link at `p` moved by the count at the place the step
leads to, less the count at `p`. -/
def turnLinksAlong {P : Type} (ahead : P → P) (g : P → ZMod 4) (lnk : P → ZMod 4) : P → ZMod 4 :=
  fun p => lnk p + g (ahead p) - g p

end APFSib.ChainRule
