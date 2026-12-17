/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 717; research, record 196)
name: APFOne_TheK4TargetAtAPairOfPlacesTheRingAWaysMovesGenerateTheFourClausesAndTheGridsTurnsAndMakingsAsMovesOfEachWay
title: The K4 target at a pair of places: the ring a set of moves generates, Paper 5's clauses 25 to 28 for two
 embeddings of a way's operations into moves of the joint, and the grid's turn and making as moves of each way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: B30 of Sib's list (Sib 477, 2026-12-14): "Draft the statement of a K4 end of record (Paper 5's clauses 25
 to 28: commuting, unital, orientation-synchronized embeddings that generate the composite) on the tied grid's
 joint. Do it as was done for D-OM: a target to check or refute, not an input." The author to the builder,
 2026-12-14 08:38 Pacific: "Let's get this sorted out." The joint is that of Def_APFPaper6_TwoWaysAtAPlace (SUPPLIED,
 not ruled); the tied grid's joint field holds one such joint at each pair of places (TwoWaysGrid.JField). The
 turn and the making are MarkWorld.relay and MarkWorld.partOn, the two parts of the grid's hop
 (APFSib.MobiusOccupant hop: a making after the turn, at the place behind or ahead).
status: SUPPLIED definitions; a target, not an input and not a claim.
statement: in words.
 1. jneg reverses every part of a joint.
 2. Generated S is the ring the moves S generate: doing nothing, each move, one after another, the sum of two, and
    the reverse of one.
 3. GoesWith h: the move h goes with sums and with the common quarter turn.
 4. unitTop, unitBottom, zero4: a way's number on its first heading alone, on its second alone, and nought. A way's
    operation opOn A B sends the first to A and the second to B; opOn unitTop unitBottom does nothing.
 5. MovesOf e: the moves an embedding e of a way's operations gives.
 6. K4Target e1 e2, for two embeddings of a way's operations into moves of the joint: (embedding) each keeps
    composites and sums and tells different operations apart; (25, commuting) a move of the first way and a move of
    the second can be done in either order; (26, unital) doing nothing on a way is doing nothing on the joint; (27,
    orientation-synchronized) each way's own quarter turn is the joint's common quarter turn; (28, generating)
    every move of the joint that goes with sums and with the common quarter turn is in the ring the two ways' moves
    generate.
 7. wayTurn1, wayTurn2, wayMake1 s, wayMake2 s: the grid's turn to the next axis, and its making on side s, done by
    the first way or by the second, as moves of the joint.
 8. TurnsAndMakings, TurnsAndKnock, MakingsAndKnock: three sets of moves.
 9. unitJoint00 to unitJoint11, readTop, readBottom, fourTerm h: the four joints of the first way on one heading
    and the second on one heading; the parts of a joint with the second way on its first heading, or on its
    second, read as one number of the first way; and the
    sum of four products of a move of the first way and a move of the second, read off what h does to the four
    unit joints.
note: Clause 28 is read as Paper 5 states it, generation of the composite: the ring generated, not only the span of
 the pairs (every_joint_is_a_sum_of_two_pairs, Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5, already
 shows the span). Moves are read at one pair of places; how the grid's hops, which move places, give moves at a pair
 is not said here. Research row: not an installed count change (record 196). No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace

set_option autoImplicit false

namespace APFOne.TheK4Target

open APFPaper6.TurnRule3 APFPaper6.TwoWays

/-- 1. The joint with every part reversed. -/
def jneg (J : Joint2) : Joint2 := jcmul (-1) 0 J

/-- 2. The ring a set of moves generates. -/
inductive Generated (S : (Joint2 → Joint2) → Prop) : (Joint2 → Joint2) → Prop
  | mem {f : Joint2 → Joint2} : S f → Generated S f
  | one : Generated S id
  | comp {f g : Joint2 → Joint2} : Generated S f → Generated S g → Generated S (f ∘ g)
  | add {f g : Joint2 → Joint2} : Generated S f → Generated S g →
      Generated S (fun J => jadd (f J) (g J))
  | neg {f : Joint2 → Joint2} : Generated S f → Generated S (fun J => jneg (f J))

/-- 3. A move that goes with sums and with the common quarter turn. -/
def GoesWith (h : Joint2 → Joint2) : Prop :=
  (∀ J K : Joint2, h (jadd J K) = jadd (h J) (h K)) ∧ ∀ J : Joint2, h (jquarter J) = jquarter (h J)

/-- 4. A way's number on its first heading alone. -/
def unitTop : Num4 := ⟨1, 0, 0, 0⟩

/-- 4. A way's number on its second heading alone. -/
def unitBottom : Num4 := ⟨0, 0, 1, 0⟩

/-- 4. Nought. -/
def zero4 : Num4 := ⟨0, 0, 0, 0⟩

/-- 5. The moves an embedding of a way's operations gives. -/
def MovesOf (e : Num4 → Num4 → Joint2 → Joint2) : (Joint2 → Joint2) → Prop :=
  fun f => ∃ A B : Num4, f = e A B

/-- 6. The K4 target at a pair of places, Paper 5's clauses 25 to 28. -/
def K4Target (e1 e2 : Num4 → Num4 → Joint2 → Joint2) : Prop :=
  (∀ A B A' B' : Num4, e1 (opOn A B A') (opOn A B B') = e1 A B ∘ e1 A' B' ∧
      e2 (opOn A B A') (opOn A B B') = e2 A B ∘ e2 A' B') ∧
    (∀ (A B A' B' : Num4) (J : Joint2), e1 (nadd A A') (nadd B B') J = jadd (e1 A B J) (e1 A' B' J) ∧
      e2 (nadd A A') (nadd B B') J = jadd (e2 A B J) (e2 A' B' J)) ∧
    (∀ A B A' B' : Num4, (e1 A B = e1 A' B' → A = A' ∧ B = B') ∧ (e2 A B = e2 A' B' → A = A' ∧ B = B')) ∧
    (∀ A B C D : Num4, e1 A B ∘ e2 C D = e2 C D ∘ e1 A B) ∧
    (e1 unitTop unitBottom = id ∧ e2 unitTop unitBottom = id) ∧
    (e1 (quarter unitTop) (quarter unitBottom) = jquarter ∧ e2 (quarter unitTop) (quarter unitBottom) = jquarter) ∧
    (∀ h : Joint2 → Joint2, GoesWith h → Generated (fun f => MovesOf e1 f ∨ MovesOf e2 f) h)

/-- 7. The first way's turn to the next axis, as a move of the joint. -/
def wayTurn1 : Joint2 → Joint2 :=
  actFirst (APFPaper6.MarkWorld.relay unitTop) (APFPaper6.MarkWorld.relay unitBottom)

/-- 7. The second way's turn to the next axis. -/
def wayTurn2 : Joint2 → Joint2 :=
  actSecond (APFPaper6.MarkWorld.relay unitTop) (APFPaper6.MarkWorld.relay unitBottom)

/-- 7. The first way's making on side `s`. -/
def wayMake1 (s : Bool) : Joint2 → Joint2 :=
  actFirst (APFPaper6.MarkWorld.partOn s unitTop) (APFPaper6.MarkWorld.partOn s unitBottom)

/-- 7. The second way's making on side `s`. -/
def wayMake2 (s : Bool) : Joint2 → Joint2 :=
  actSecond (APFPaper6.MarkWorld.partOn s unitTop) (APFPaper6.MarkWorld.partOn s unitBottom)

/-- 8. Each way's turn and makings. -/
def TurnsAndMakings : (Joint2 → Joint2) → Prop :=
  fun f => f = wayTurn1 ∨ f = wayTurn2 ∨ (∃ s : Bool, f = wayMake1 s) ∨ ∃ s : Bool, f = wayMake2 s

/-- 8. Each way's turn, and the common quarter turn. -/
def TurnsAndKnock : (Joint2 → Joint2) → Prop :=
  fun f => f = wayTurn1 ∨ f = wayTurn2 ∨ f = jquarter

/-- 8. Each way's makings, and the common quarter turn. -/
def MakingsAndKnock : (Joint2 → Joint2) → Prop :=
  fun f => (∃ s : Bool, f = wayMake1 s) ∨ (∃ s : Bool, f = wayMake2 s) ∨ f = jquarter

/-- 9. The joint of the first way on its first heading and the second on its first. -/
def unitJoint00 : Joint2 := (unitTop, zero4)

/-- 9. The first way on its first heading, the second on its second. -/
def unitJoint01 : Joint2 := (unitBottom, zero4)

/-- 9. The first way on its second heading, the second on its first. -/
def unitJoint10 : Joint2 := (zero4, unitTop)

/-- 9. The first way on its second heading, the second on its second. -/
def unitJoint11 : Joint2 := (zero4, unitBottom)

/-- 9. The parts of a joint with the second way on its first heading, read as one number of the first way. -/
def readTop (v : Joint2) : Num4 := ⟨v.1.r, v.1.x, v.2.r, v.2.x⟩

/-- 9. The parts of a joint with the second way on its second heading, read as one number of the first way. -/
def readBottom (v : Joint2) : Num4 := ⟨v.1.y, v.1.z, v.2.y, v.2.z⟩

/-- 9. The sum of four products of a move of the first way and a move of the second, read off `h`. -/
def fourTerm (h : Joint2 → Joint2) (J : Joint2) : Joint2 :=
  jadd
    (jadd (actFirst (readTop (h unitJoint00)) (readTop (h unitJoint10)) (actSecond unitTop zero4 J))
      (actFirst (readBottom (h unitJoint00)) (readBottom (h unitJoint10)) (actSecond unitBottom zero4 J)))
    (jadd (actFirst (readTop (h unitJoint01)) (readTop (h unitJoint11)) (actSecond zero4 unitTop J))
      (actFirst (readBottom (h unitJoint01)) (readBottom (h unitJoint11)) (actSecond zero4 unitBottom J)))

end APFOne.TheK4Target
