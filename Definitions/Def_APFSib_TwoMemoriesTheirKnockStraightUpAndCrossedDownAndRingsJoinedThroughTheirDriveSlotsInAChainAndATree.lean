/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_TwoMemoriesTheirKnockStraightUpAndCrossedDownAndRingsJoinedThroughTheirDriveSlotsInAChainAndATree
title: Two memories and their knock, straight up and crossed down; and rings joined through their drive slots, in a
 chain and in a tree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 23:36 Pacific: "lets formalize these parts: Two memories, copied straight up
 and crossed down ... Many rings joined through their drive slots".
status: SUPPLIED (definitions only). Part 1 names what is read off E4. Part 2 is this seat's construction: nothing on
 file says what drives a place's input, or that one place's output drives another's drive slots.
statement: Part 1. memKnock: the two memories' knock on (input, mark 3, mark 7): the input is crossed; crossed to
 marked, memory B is written from memory A straight (7 takes 3); crossed to unmarked, memory A is written from memory
 B crossed (3 takes the opposite of 7, which is 6). memKnockStraight: the same with the copy back straight (3 takes 7).
 memOf: a state of E4 read on its two memories. sgn and memNumber: a mark marked reads 1, unmarked reads −1, so the
 two memories read a number. knockOrder c: the order in which a knock from held state c turns E4's marks.
 Part 2. Drive k: for each of k rings, what its drive slots read: the world's input (none) or a named output mark of a
 named ring. driveValue: that value. stepJoined: every ring steps as E4, its drive slots reading its drive. runJoined:
 the step done again and again. chainDrive k o: ring 0 driven by the world, ring r + 1 by mark o of ring r.
 heldIndex x: held state x mod 4. chainConfig k N: ring r at held state (N / 2^r) mod 4. worldAt N: the world's input
 after N knocks. treeDrive: ring 0 driven by the world, ring 1 by its mark 3, ring 2 by its mark 7. treeConfig N:
 the root at N mod 4, ring 1 at (N / 2) mod 4, ring 2 at (1 + (N + 1) / 2) mod 4.
note: The drive slots are the slots of E4 that hold the input (marks 0 and 4), shown in the theorem file. Part 2 is a
 what-if: it puts another ring's output in those slots and asks what follows; it is not offered as how places are
 joined. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRingAndTheNumbersSideBySideAKnockAndTheTwoOutputsReadingsTheWordsThatRunFromEachAndTheNumberEachHeldStateIsReadAs

set_option autoImplicit false

namespace APFSib.TwoMemories

open APFSib.EightMarks APFSib.FifthRest APFSib.RingAsNumber

/-! ### Part 1: the two memories -/

/-- The two memories' knock on (input, mark 3, mark 7). Crossed to marked: B from A, straight.
Crossed to unmarked: A from B, crossed. -/
def memKnock : Bool × Bool × Bool → Bool × Bool × Bool
  | (i, a, b) => if i then (false, !b, b) else (true, a, a)

/-- The same knock with the copy back straight. -/
def memKnockStraight : Bool × Bool × Bool → Bool × Bool × Bool
  | (i, a, b) => if i then (false, b, b) else (true, a, a)

/-- A state of E4, at an input, read on its two memories: the input and marks 3 and 7. -/
def memOf (a : Bool) (z : Fin 8 → Bool) : Bool × Bool × Bool := (a, z 3, z 7)

/-- A mark marked reads 1; unmarked, −1. -/
def sgn (x : Bool) : ℤ := if x then 1 else -1

/-- The number the two memories read. -/
def memNumber (s : Bool × Bool × Bool) : ℤ × ℤ := (sgn s.2.1, sgn s.2.2)

/-- The order in which a knock from held state `c` turns E4's marks, one at each step. -/
def knockOrder : Fin 4 → Fin 4 → Fin 8 :=
  ![![4, 5, 7, 6], ![0, 2, 3, 5], ![0, 1, 6, 7], ![4, 3, 2, 1]]

/-! ### Part 2: rings joined through their drive slots -/

/-- What each of `k` rings' drive slots read: the world's input (`none`) or a mark of a ring. -/
abbrev Drive (k : ℕ) : Type := Fin k → Option (Fin k × Fin 8)

/-- The value ring `r`'s drive slots read. -/
def driveValue {k : ℕ} (d : Drive k) (w : Bool) (z : Fin k → Fin 8 → Bool) (r : Fin k) : Bool :=
  match d r with
  | none => w
  | some po => z po.1 po.2

/-- Every ring steps as E4, its drive slots reading its drive. -/
def stepJoined {k : ℕ} (d : Drive k) (w : Bool) (z : Fin k → Fin 8 → Bool) : Fin k → Fin 8 → Bool :=
  fun r => step e4Net (driveValue d w z r) (z r)

/-- The joined step done `t` times. -/
def runJoined {k : ℕ} (d : Drive k) (w : Bool) (z : Fin k → Fin 8 → Bool) (t : ℕ) :
    Fin k → Fin 8 → Bool :=
  (stepJoined d w)^[t] z

/-- The chain: ring 0 driven by the world, ring `r + 1` by mark `o` of ring `r`. -/
def chainDrive (k : ℕ) (o : Fin 8) : Drive k := fun r =>
  if h : r.val = 0 then none else some (⟨r.val - 1, by omega⟩, o)

/-- Held state `x` mod 4. -/
def heldIndex (x : ℕ) : Fin 4 := ⟨x % 4, Nat.mod_lt _ (by decide)⟩

/-- The chain after `N` knocks of the world: ring `r` at held state `(N / 2^r) mod 4`. -/
def chainConfig (k N : ℕ) : Fin k → Fin 8 → Bool := fun r => e4HeldStates (heldIndex (N / 2 ^ r.val))

/-- The world's input after `N` knocks. -/
def worldAt (N : ℕ) : Bool := decide (N % 2 = 1)

/-- The tree: ring 0 driven by the world, ring 1 by its mark 3, ring 2 by its mark 7. -/
def treeDrive : Drive 3 := ![none, some (0, 3), some (0, 7)]

/-- The tree after `N` knocks of the world. -/
def treeConfig (N : ℕ) : Fin 3 → Fin 8 → Bool :=
  ![e4HeldStates (heldIndex N), e4HeldStates (heldIndex (N / 2)),
    e4HeldStates (heldIndex (1 + (N + 1) / 2))]

end APFSib.TwoMemories
