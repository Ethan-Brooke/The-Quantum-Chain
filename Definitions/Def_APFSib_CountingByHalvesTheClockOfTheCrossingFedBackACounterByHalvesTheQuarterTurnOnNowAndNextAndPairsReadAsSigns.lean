/-
APF Foundation Ledger — definition node (Sib, counting pass 1, 2026-12-11; not gated, not reviewed)
name: APFSib_CountingByHalvesTheClockOfTheCrossingFedBackACounterByHalvesTheQuarterTurnOnNowAndNextAndPairsReadAsSigns
title: Counting by halves: the clock of the crossing fed back, a counter by halves, the quarter turn on now and next, and pairs read as signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 07:48 ("Been thinking about the Spencer brown modulator. Let's derive it from
 first principals."). Laws of Form, Chapter 11: E3 (the crossing fed back), the modulator E4, and p. 65 ("counting
 is the contrary of remembering"); Chapter 11 is in the basement (ruling of 26 November).
status: SUPPLIED definitions. Nothing here is an input or a world; no circuit is assumed.
statement: Clock x: a reading that turns over at every step (E3 in time). HalvesTheClock o: a reading that turns over once in
 every two steps. quarter: the step on a pair of readings, now and next (the next becomes now, now crossed becomes
 next); quarter': the other sense. crossBoth. sign and asNumber: a reading as plus or minus one, a pair as a Gaussian
 number.
note: The definitions name what a modulator does, not how it is wired.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace APFSib.Counting

/-- The crossing fed back (Chapter 11's E3): a reading that turns over at every step. -/
def Clock (x : ℕ → Bool) : Prop := ∀ t, x (t + 1) = !x t

/-- A counter by halves: a reading that turns over once in every two steps. -/
def HalvesTheClock (o : ℕ → Bool) : Prop := ∀ t, o (t + 2) = !o t

/-- The step on a pair of readings, now and next: the next becomes now, and now, crossed, becomes next. -/
def quarter (p : Bool × Bool) : Bool × Bool := (p.2, !p.1)

/-- The other sense of the turn. -/
def quarter' (p : Bool × Bool) : Bool × Bool := (!p.2, p.1)

/-- Crossing both readings. -/
def crossBoth (p : Bool × Bool) : Bool × Bool := (!p.1, !p.2)

/-- A reading as a sign, and a pair of readings as a Gaussian number. -/
def sign (b : Bool) : GaussianInt := if b then -1 else 1
def asNumber (p : Bool × Bool) : GaussianInt := sign p.1 + ⟨0, 1⟩ * sign p.2

end APFSib.Counting
