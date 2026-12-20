/-
APF Foundation Ledger — definitions DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_ALightClockTheFrontAlongAnAxisTheReplyTheExchangeAndTheRedrawOnK1sRingAndTheClocksRun
title: A light clock: the place n steps along an axis, the part of a number with the axis and against it, a quarter
 turn of a pair and where two pairs meet; on K1's ring the exchange of four pairs of gates, the rest named by its two
 output signs, the redraw and the knock; and the clock's run, the exchange at each arrival
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 14:55: "Yes, build out and fully formalize- tie in with previous work on
 perturbations and interference" (he wrote "pretentious"; at 14:55 "Perterbations"), answering this seat's offer to
 type the Seeker's 303B test: a flight out and back over L steps whose arrival triggers the exchange. Builds on the
 grid motion of 8 December (box of reach, runTicks), the E4 ring of 18 and 19 December, and the Seeker's 303.
status: definitions only. Items 1 to 5 are on the grid's tick (MarkGrid.tickField, its relay). Items 6 to 10 are on K1's
 side and ring with its two moves. SUPPLIED, and named so: item 8's redraw and item 10's clock are protocols, not
 steps derived from the inputs; the clock's coupling (that an arrival triggers the exchange) is a schedule given
 here, not derived from the world's own words.
statement: in words.
 1. stepsAhead k n c, stepsBehind k n c: the place n steps ahead of c along axis k, or behind.
 2. withPart q, againstPart q: a number's two parts with the axis and against it, the other two set to nought.
 3. ofAgainst u: the number with nought parts with the axis and the pair u against it.
 4. turnPair (a, b) = (b, -a): a quarter turn of a pair.
 5. meet u v: the weight of the sum of two pairs, where two returned fronts meet; wt2 u, a pair's weight.
 6. pairSwap and exchange: the exchange of four pairs of gates, 0 with 4, 1 with 5, 2 with 3 and 6 with 7, the
    side kept. It is record 104's renaming of a held ring, and the Seeker's 303 exchange.
 7. restOfOutputs: the rest whose output signs at marks 3 and 7 are the two given.
 8. redraw: the rest with both output signs crossed (the Seeker's 303 redraw wire on K1's ring).
 9. knock: K1's knock, a turn of the side and four updates.
 10. clockStep L t and clockFrom L s n: one update each tick, and the exchange after every tick that ends at a
     multiple of L; clockFrom runs n ticks from the time s.
 11. phasePair u j: the pair u turned j quarter turns, the reading of rest j as a number (a dictionary, named so).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_SibsGridMotionABoxOfReachTheBackTickTheFieldCarriedRoundAWaveAlongAnAxisItsStepAndWhatAPlaceSendsAheadAndBehind
import Definitions.Def_APFSib_E4OnK1sSideAndRingTwoMovesTheStatesReachedFromTheRestsThreeReadingsAndCertificatesOfTheirCausalStates
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.LightClock

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.GridMotion APFSib.Predictor APFSib.E4Ring

/-- 1. The place `n` steps ahead of `c` along axis `k`. -/
def stepsAhead (k : Fin 3) : ℕ → V3 → V3
  | 0, c => c
  | n + 1, c => ahead k (stepsAhead k n c)

/-- 1. The place `n` steps behind `c` along axis `k`. -/
def stepsBehind (k : Fin 3) : ℕ → V3 → V3
  | 0, c => c
  | n + 1, c => behind k (stepsBehind k n c)

/-- 2. The part of a number with the axis. -/
def withPart (q : Num4) : Num4 := ⟨q.r, q.x, 0, 0⟩

/-- 2. The part of a number against the axis. -/
def againstPart (q : Num4) : Num4 := ⟨0, 0, q.y, q.z⟩

/-- 3. The number with nought parts with the axis and the pair `u` against it. -/
def ofAgainst (u : ℤ × ℤ) : Num4 := ⟨0, 0, u.1, u.2⟩

/-- 4. A quarter turn of a pair. -/
def turnPair (u : ℤ × ℤ) : ℤ × ℤ := (u.2, -u.1)

/-- 5. Where two pairs meet: the weight of their sum. -/
def meet (u v : ℤ × ℤ) : ℤ := (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2

/-- 5. A pair's weight. -/
def wt2 (u : ℤ × ℤ) : ℤ := u.1 ^ 2 + u.2 ^ 2

/-- 6. The four pairs of gates exchanged. -/
def pairSwap (k : Fin 8) : Fin 8 := ![4, 5, 3, 2, 0, 1, 7, 6] k

/-- 6. The exchange: each gate read from its partner, the side kept. -/
def exchange (s : E4Ring.St) : E4Ring.St := (s.1, fun k => s.2 (pairSwap k))

/-- 7. The rest whose output signs at marks 3 and 7 are the two given. -/
def restOfOutputs : Bool → Bool → Fin 4
  | true, false => 0
  | true, true => 1
  | false, true => 2
  | false, false => 3

/-- 8. The redraw: the rest with both output signs crossed. -/
def redraw (s : E4Ring.St) : E4Ring.St := rest (restOfOutputs (!s.2 3) (!s.2 7))

/-- 9. K1's knock: a turn of the side and four updates. -/
def knock (s : E4Ring.St) : E4Ring.St := run move [false, true, true, true, true] s

/-- 10. One tick of the clock at time `t`: an update, and the exchange when the tick ends at a multiple of `L`. -/
def clockStep (L t : ℕ) (s : E4Ring.St) : E4Ring.St := if L ∣ t + 1 then exchange (move true s) else move true s

/-- 10. The clock run for `n` ticks from the time `s0`. -/
def clockFrom (L s0 : ℕ) : ℕ → E4Ring.St → E4Ring.St
  | 0, x => x
  | n + 1, x => clockStep L (s0 + n) (clockFrom L s0 n x)

/-- 11. The pair \`u\` turned \`j\` quarter turns: rest \`j\` read as a number. -/
def phasePair (u : ℤ × ℤ) (j : Fin 4) : ℤ × ℤ := turnPair^[j.val] u

end APFSib.LightClock
