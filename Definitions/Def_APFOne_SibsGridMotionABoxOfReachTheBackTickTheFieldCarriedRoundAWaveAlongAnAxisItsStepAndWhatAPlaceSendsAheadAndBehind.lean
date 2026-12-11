/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_SibsGridMotionABoxOfReachTheBackTickTheFieldCarriedRoundAWaveAlongAnAxisItsStepAndWhatAPlaceSendsAheadAndBehind
title: Sib's grid motion, in tree form: a box of reach, ticks run in turn, the back tick, a field doubled, the field
 carried round the diagonal, whole quarter turns, a wave along an axis and its step, a number's weight, what a place
 sends ahead and behind, the places one step from a set, and a place's coordinate along an axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 07:21 Pacific: "pursue the lead, and check on sibs,
 velocity, and motion items. Make sure those are attached to the spine also." A direction; not a ruling. Sib's MSG 232
 (06:20), section 4, and her check file Mechanics/GridMotion.lean (15fb8f3b…6371, in her package
 sib_the_grids_motion_mechanics_check_2026-12-08.zip, b6567a59…37f5), built at this seat with her results. Her
 sixteen definitions are carried here word for word, in this seat's namespace, so that the theorem file beside this
 one holds none.
status: SUPPLIED definitions, Sib's typing choices, none ruled. They are about the world of marks' tick tickField,
 which is the tick at nought links (Sib, 27 November).
statement: definitions only, and no claim: InBox, NoughtOutside, runTicks, relayBack, backTick, twice, rotBack,
 carryRound, turns, wave, waveStep, wt, sentAhead, sentBehind, oneStep, coord.
note: Beside the chain, not under it. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFPaper6.MarkWorld (relay)

namespace APFOne.GridMotion

/-- The places no further than `n` steps from `c` along each axis. -/
def InBox (c : V3) (n : ℤ) (p : V3) : Prop :=
  c.x - n ≤ p.x ∧ p.x ≤ c.x + n ∧ c.y - n ≤ p.y ∧ p.y ≤ c.y + n ∧ c.z - n ≤ p.z ∧ p.z ≤ c.z + n

/-- A field nought at every place outside the box. -/
def NoughtOutside (c : V3) (n : ℤ) (ψ : V3 → Num4) : Prop := ∀ p, ¬ InBox c n p → ψ p = ⟨0, 0, 0, 0⟩

/-- A run of ticks, axis by axis. -/
def runTicks : List (Fin 3) → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | k :: l, ψ => runTicks l (tickField k ψ)

/-- The relay read back. -/
def relayBack (q : Num4) : Num4 := ⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩

/-- The back tick: what a place relayed is gathered from where its two parts went, and read back. -/
def backTick (k : Fin 3) (φ : V3 → Num4) : V3 → Num4 := fun p =>
  relayBack ⟨(φ (ahead k p)).r, (φ (ahead k p)).x, (φ (behind k p)).y, (φ (behind k p)).z⟩

/-- A field doubled. -/
def twice (ψ : V3 → Num4) : V3 → Num4 := fun p => ⟨2 * (ψ p).r, 2 * (ψ p).x, 2 * (ψ p).y, 2 * (ψ p).z⟩

/-- The grid turned about the diagonal: the axes relabelled first to second to third to first. -/
def rotBack (p : V3) : V3 := ⟨p.y, p.z, p.x⟩

/-- A field carried round the diagonal. -/
def carryRound (ψ : V3 → Num4) : V3 → Num4 := fun p => ψ (rotBack p)

/-- `n` quarter turns, `n` a whole number read modulo four. -/
def turns (n : ℤ) (q : Num4) : Num4 := iTurn^[(n % 4).toNat] q

/-- A wave along the axis `k`: the number `q` at the origin, turned `n` quarter turns for each step along `k`. -/
def wave (k : Fin 3) (n : ℤ) (q : Num4) : V3 → Num4 := fun p =>
  turns (n * ([p.x, p.y, p.z].getD k.val 0)) q

/-- The step a wave's number takes in one tick. -/
def waveStep (n : ℤ) (q : Num4) : Num4 :=
  ⟨(turns (-n) (relay q)).r, (turns (-n) (relay q)).x, (turns n (relay q)).y, (turns n (relay q)).z⟩

/-- The weight of a number. -/
def wt (q : Num4) : ℤ := q.r * q.r + q.x * q.x + q.y * q.y + q.z * q.z

/-- What a number sends ahead, as weight: the part with the axis of what it relays. -/
def sentAhead (q : Num4) : ℤ := (relay q).r * (relay q).r + (relay q).x * (relay q).x

/-- What a number sends behind, as weight: the part against the axis of what it relays. -/
def sentBehind (q : Num4) : ℤ := (relay q).y * (relay q).y + (relay q).z * (relay q).z

/-- The places a field nought off `S` can reach in one tick along `k`. -/
def oneStep (k : Fin 3) (S : Finset V3) : Finset V3 := S.image (ahead k) ∪ S.image (behind k)

/-- A place's coordinate along an axis. -/
def coord (k : Fin 3) (p : V3) : ℤ := [p.x, p.y, p.z].getD k.val 0

end APFOne.GridMotion
