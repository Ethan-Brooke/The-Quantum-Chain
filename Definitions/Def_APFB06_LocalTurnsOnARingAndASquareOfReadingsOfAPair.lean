/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair
title: Two fuller supplied worlds for a relation held with its members raw: a ring of three members and three links with a turn at each member, and a square of nine readings of a pair whose rows and columns are the families read together
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 05:03 Pacific: "Feels like this is the right track but only a partial match
 for gauge and quantum. Can we strengthen and make it a full match for each? Do we need to reconsider our
 our language also", and "On pairs - should we reconsider this language also?". A direction. No ruling.
 The two limits named in NOTE_builder_pass224 section 4: gauge needs the stronger raw form (record sets
 that cannot all be kept together, NOTE_gauge_on_the_occupant_2026-11-14 item 3) and moves unseen at each
 member, not only the common one (codebank apf/gauge_quotient_ledger.py, GQL-1 and GQL-2 as that note
 quotes them); quantum needs relations held along complementary readings. The square is the Peres-Mermin
 square (Peres 1990, Mermin 1990), laid out as row 0: X1, X2, X1X2; row 1: Z2, Z1, Z1Z2; row 2: X1Z2,
 Z1X2, Y1Y2, on general knowledge; a reading true means the value -1. Abramsky, Mansfield and Barbosa,
 "The Cohomology of Non-Locality and Contextuality" (QPL 2011, EPTCS 95), treat this square and GHZ as
 obstructions to a global section.
status: SUPPLIED worlds in the vocabulary of Def_APFPaper1_RecordOccupant. Every combination of sides of
 the readings is a potential state, so B02's second sentence holds in each. Not worlds of the declared
 forms. Nothing here is a gauge group, an amplitude or a weight: the readings are yes or no.
statement: in words.
 1. Ring: three members and three links, link k joining member k to member k + 1. A state is a side for
    each member and a value for each link.
 2. string k: whether member k, link k and member k + 1 come to an odd count; loop: whether the three
    links do.
 3. localTurn i turns member i over together with the two links at it.
 4. A record of the ring says that the loop has a value, that a string has a value, or that a member has
    a side.
 5. UnseenByLocalTurns: every turn at a member keeps what the record allows.
 6. Square: nine readings of a pair in three rows and three columns; a state gives each a value.
 7. linePar: the odd count of a row or of a column; the record of a line says the rows and the first two
    columns come to even, the last column to odd; a record that a reading is true.
 8. lines: the six records of the lines.
 9. singletHeld: the three rows, the last column, and that each reading of the pair in the last column
    (X1X2, Z1Z2, Y1Y2) is true, that is opposed; the records of the singlet, on general knowledge.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFB06_JointByTheTie
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace APFB06.ByTheTie.Ring

/-- 1. A state of the ring: a side for each member, a value for each link. -/
abbrev GS : Type := (Fin 3 → Bool) × (Fin 3 → Bool)

def memberSide : Fin 3 → GS → Bool := fun i x => x.1 i

def linkValue : Fin 3 → GS → Bool := fun k x => x.2 k

/-- 2. Member `k`, link `k`, member `k + 1`. -/
def string (k : Fin 3) (x : GS) : Bool := xor (xor (x.1 k) (x.2 k)) (x.1 (k + 1))

/-- The three links. -/
def loop (x : GS) : Bool := xor (xor (x.2 0) (x.2 1)) (x.2 2)

/-- 3. Turn member `i` over, with the two links at it. -/
def localTurn (i : Fin 3) (x : GS) : GS :=
  (fun j => if j = i then !x.1 j else x.1 j, fun k => if k = i ∨ k + 1 = i then !x.2 k else x.2 k)

/-- 4. The records of the ring. -/
inductive GRec
  | loopIs (b : Bool)
  | stringIs (k : Fin 3) (b : Bool)
  | sideIs (i : Fin 3) (b : Bool)
  deriving DecidableEq

def allowsG : GRec → GS → Prop
  | .loopIs b, x => loop x = b
  | .stringIs k b, x => string k x = b
  | .sideIs i b, x => x.1 i = b

instance (r : GRec) (x : GS) : Decidable (allowsG r x) := by
  cases r <;> unfold allowsG <;> infer_instance

/-- 5. A record that every turn at a member keeps. -/
def UnseenByLocalTurns (r : GRec) : Prop := ∀ (i : Fin 3) (x : GS), allowsG r x → allowsG r (localTurn i x)

end APFB06.ByTheTie.Ring

namespace APFB06.ByTheTie.Square

/-- 6. A state of the square: a value for each of the nine readings. -/
abbrev SqS : Type := Fin 3 × Fin 3 → Bool

def cell : Fin 3 × Fin 3 → SqS → Bool := fun p x => x p

/-- 7. The odd count of row `k` (`isRow`) or of column `k`. -/
def linePar (isRow : Bool) (k : Fin 3) (x : SqS) : Bool :=
  if isRow then xor (xor (x (k, 0)) (x (k, 1))) (x (k, 2))
  else xor (xor (x (0, k)) (x (1, k))) (x (2, k))

/-- What the record of a line says: rows and the first two columns even, the last column odd. -/
def lineTarget (isRow : Bool) (k : Fin 3) : Bool := !isRow && decide (k = 2)

inductive SqRec
  | line (isRow : Bool) (k : Fin 3)
  | isTrue (p : Fin 3 × Fin 3)
  deriving DecidableEq

def allowsSq : SqRec → SqS → Prop
  | .line isRow k, x => linePar isRow k x = lineTarget isRow k
  | .isTrue p, x => x p = true

instance (r : SqRec) (x : SqS) : Decidable (allowsSq r x) := by
  cases r <;> unfold allowsSq <;> infer_instance

/-- 8. The six records of the lines. -/
def lines : Finset SqRec :=
  {.line true 0, .line true 1, .line true 2, .line false 0, .line false 1, .line false 2}

/-- 9. What the singlet holds: the rows, the last column, and the pair opposed along each axis. -/
def singletHeld : Finset SqRec :=
  {.line true 0, .line true 1, .line true 2, .line false 2, .isTrue (0, 2), .isTrue (1, 2),
    .isTrue (2, 2)}

end APFB06.ByTheTie.Square
