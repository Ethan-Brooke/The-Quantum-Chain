/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFB06_JointByTheTieWorldsOfTwoPlacesAndOfThree
title: Three small supplied worlds for joint by the tie: two places with one joint record that they are alike; three places with two such records, one for each neighbouring pair; and three places with one record that they differ an even number of times
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-26 21:46 Pacific: "Proceed with 1-3, Check that it works with quantum and gauge",
 to this seat's step 2: a small world with two places, one joint record, and an occupant that keeps only
 that record. A direction. No ruling. The world of three places by parity answers the call the pull-back
 seat left in RULING_jointness_stops_at_pairs_2026-11-14: "Expected, not built: a world ... with a three-way
 record". It is built here in the occupant's vocabulary only, not as a world of the declared forms.
status: SUPPLIED worlds in the vocabulary of Def_APFPaper1_RecordOccupant. A potential state is a side for
 each place; every combination of sides is a potential state, so B02's second sentence holds in each. A
 record allows the states it is true of. These are not worlds of the declared forms: they have no
 contexts, protocols or words. Where the declared forms are met, it is in the one world (see
 Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form).
statement: in words.
 1. Two places: a state is a side for each of two places; a distinction reads one place; a record is the
    joint record that the two are alike, or a record that one place is on one side.
 2. Kjoint keeps only the joint record; Kapart keeps a record of each place's own side; pin gives a place a
    side; turnOver turns every place over; turnOne turns one place over.
 3. Three places by pairs: a record that places 0 and 1 are alike, or that places 1 and 2 are; KP keeps
    both.
 4. Three places by parity: one record, that the three differ an even number of times; KQ keeps it;
    parity3 reads whether they differ an odd number of times.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFB06_JointByTheTie
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace APFB06.ByTheTie.TwoPlaces

/-- 1. A state of two places: a side for each. -/
abbrev X : Type := Fin 2 → Bool

/-- A distinction reads one place. -/
def reads : Fin 2 → X → Bool := fun i x => x i

/-- A record: the joint record that the two are alike (`none`), or that place `i` is on side `b`. -/
abbrev Rec : Type := Option (Fin 2 × Bool)

def allows : Rec → X → Prop
  | none, x => x 0 = x 1
  | some (i, b), x => x i = b

/-- 2. The occupant that keeps only the joint record. -/
def Kjoint : Finset Rec := {none}

/-- The occupant that keeps a record of each place's own side. -/
def Kapart (b0 b1 : Bool) : Finset Rec := {some (0, b0), some (1, b1)}

/-- The record that gives place `i` side `b`. -/
def pin (i : Fin 2) (b : Bool) : Rec := some (i, b)

/-- Every place turned over. -/
def turnOver : X → X := fun x i => !x i

/-- One place turned over. -/
def turnOne (i : Fin 2) : X → X := fun x j => if j = i then !x j else x j

end APFB06.ByTheTie.TwoPlaces

namespace APFB06.ByTheTie.ThreePlaces

/-- A state of three places: a side for each. -/
abbrev X3 : Type := Fin 3 → Bool

def reads3 : Fin 3 → X3 → Bool := fun i x => x i

/-- 3. By pairs: `true` is the record that places 0 and 1 are alike, `false` that places 1 and 2 are. -/
def allowsP : Bool → X3 → Prop
  | true, x => x 0 = x 1
  | false, x => x 1 = x 2

def KP : Finset Bool := {true, false}

/-- 4. By parity: one record, that the three differ an even number of times. -/
def parity3 : X3 → Bool := fun x => xor (xor (x 0) (x 1)) (x 2)

def allowsQ : Unit → X3 → Prop := fun _ x => parity3 x = false

def KQ : Finset Unit := {()}

end APFB06.ByTheTie.ThreePlaces
