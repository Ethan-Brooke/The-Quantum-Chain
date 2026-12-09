/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_ARingOfMarksGivenAnyInput
title: A ring of marks given any input process, the crossings of an input process, and a world in which a side can be knocked over once only
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 17:39 Pacific time ("The wave comes from the two different ends
 of Spencer browns mark, the generate the process of inputs. Derive it - check we haven’t already done so
 first. In lean and bound to spine"). The archive's Def_LawsOfForm_Modulator (sha256
 19decfe7be7898751ee60005463ff36e152b99485b37e74013d0fc3b86a6a35b, carried unchanged in pass 186), whose
 sampledTrace holds one fixed input process; drivenTrace is the same run with the input process left
 free. Def_APFPaper1_Enforce_MaintainsAgainst of pass 184, for the shape of the second world.
 FOUNDATION_INPUTS is not consumed. The file imported carries no heading of this ledger.
standing: three definitions, and a supplied world of one abbreviation and three definitions. Each is a
 map or a set, not a claim. drivenTrace does not say that any process gives a ring its input.
statement: three definitions, a world, and no claim.
contents: drivenTrace step hold a s: the states of a ring of marks sampled after each input of the process
 a has been held for hold gate steps, from the state s. heldBefore b a k: the input held just before
 input k, which is b before the first. crossings b a k: how many of the first k inputs differ from the
 input held before them, that is, how many times the input has gone from one end of the mark to the
 other. OnceOnly: states are a side and a second part; the one perturbation turns the side over where
 the second part is marked; of two protocols the first lets the perturbation stand and the second puts
 the side back and unmarks the second part; the second keeps a record and the first keeps none.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Set.Basic

set_option autoImplicit false
namespace APFPaper5.K1
open LawsOfForm

/-- The run of a ring of marks given any input process: input `a k` is held for `hold` gate steps. -/
def drivenTrace {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool) (hold : Nat)
    (a : Nat → Bool) (initial : Fin n → Bool) : Nat → Fin n → Bool
  | 0 => initial
  | k + 1 => settle step (a k) hold (drivenTrace step hold a initial k)

/-- The input held just before input `k`: the end `b` the ring starts settled at, then the inputs in
turn. -/
def heldBefore (b : Bool) (a : Nat → Bool) : Nat → Bool
  | 0 => b
  | k + 1 => a k

/-- How many of the first `k` inputs are at the other end of the mark from the input before. -/
def crossings (b : Bool) (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => crossings b a k + (if a k = heldBefore b a k then 0 else 1)

/- A world that meets the two hypotheses of pass 184 and in which the side can be knocked over once
only. A state is the side and whether it can still be knocked over. -/
namespace OnceOnly

abbrev St : Type := Bool × Bool

/-- One perturbation: it turns the side over where the second part is marked, and nowhere else. -/
def pert : Set (St → St) := {t | t = fun z => (xor z.1 z.2, z.2)}

/-- Two protocols. The first lets the perturbation stand. The second puts the side back as it was and
unmarks the second part. -/
def after (q : Bool) (t : St → St) (z : St) : St := if q then (z.1, false) else t z

/-- The second protocol keeps a record; the first keeps none. -/
def keeps (q : Bool) : Prop := q = true

end OnceOnly

end APFPaper5.K1
