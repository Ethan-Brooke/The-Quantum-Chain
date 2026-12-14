/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_ThePlacesTwoOutputsAsSignsAndAsOneGaussianNumberThePlainExchangeTheSignedExchangeAndTheTwoTwists
title: A place's two outputs read as signs and as one Gaussian number; the plain exchange of the two parts, an exchange with signs, and the two twists
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 07:31 Pacific: "Yes formalize". That answered this
 seat's question of 07:28: should it type in one file that a signed exchange is the knock, that a plain exchange
 gives only a sign, and that the twist's sense is the hand. Before that, the author at 07:28: "Could it go around
 twice because I'm super position would need it to go in both directions?" Also drawn on: Sib's BOOKMARK of
 9 December (the hand and the arrow fixed together, held in the raw form's twist); the 14 November ruling (the
 raw form has no side); record 104 (a sign turned); row 555 (the quarter turn is the rings exchanged, then
 ring 0 knocked twice); and the K2 knock on a place's two outputs (record 122's definition file).
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. sgn: a side read as a sign, one if drawn and minus one if not. sgnPair: a place's two outputs read so.
 2. exchange: the two parts exchanged, with no sign. This is how one circuit of a strip with no twist acts on
    a carrier whose two parts are its two sides.
 3. signedExchange a b: the first part reads the second times a, and the second reads the first times b.
 4. twistL: the first part reads the second crossed. twistR: the second part reads the first crossed. These
    are the two senses of a twisted circuit.
 5. negPair: both parts crossed.
 6. toG: the two parts read as one Gaussian number, the first as its real part. iU: the quarter turn, the
    Gaussian number i.
note: Item 2 and item 4 say what a circuit is taken to be. That a circuit of the raw form's strip acts on its
 two sides as a plain or a twisted exchange is a reading, not typed. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace APFOccupant.StripCircuit

/-- 1. A side read as a sign: one if drawn, minus one if not. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- 1. A place's two outputs read as signs. -/
def sgnPair (x : Bool × Bool) : ℤ × ℤ := (sgn x.1, sgn x.2)

/-- 2. The plain exchange of the two parts. -/
def exchange (x : ℤ × ℤ) : ℤ × ℤ := (x.2, x.1)

/-- 3. An exchange with signs: the first part reads the second times `a`, the second reads the first times `b`. -/
def signedExchange (a b : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (a * x.2, b * x.1)

/-- 4. The twist of one sense: the first part reads the second crossed. -/
def twistL (x : ℤ × ℤ) : ℤ × ℤ := (-x.2, x.1)

/-- 4. The twist of the other sense: the second part reads the first crossed. -/
def twistR (x : ℤ × ℤ) : ℤ × ℤ := (x.2, -x.1)

/-- 5. Both parts crossed. -/
def negPair (x : ℤ × ℤ) : ℤ × ℤ := (-x.1, -x.2)

/-- 6. The two parts read as one Gaussian number, the first its real part. -/
def toG (x : ℤ × ℤ) : GaussianInt := ⟨x.1, x.2⟩

/-- 6. The quarter turn, the Gaussian number `i`. -/
def iU : GaussianInt := ⟨0, 1⟩

end APFOccupant.StripCircuit
