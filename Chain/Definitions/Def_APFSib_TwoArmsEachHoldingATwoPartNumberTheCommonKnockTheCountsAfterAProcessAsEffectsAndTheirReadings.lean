/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_TwoArmsEachHoldingATwoPartNumberTheCommonKnockTheCountsAfterAProcessAsEffectsAndTheirReadings
title: Two arms, each holding a two-part number; the common knock; the counts after a process as effects; and
 their readings
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-12-03, 09:58 Pacific, to proceed with joining the two ends of
 the chain statement of 09:42. CHAIN, version 2, join 2. The carrier of 2026-11-13 (APFPaper5.K3: two held
 components of two parts each, with records of each component, of their sum, and of one against the other
 turned a quarter). This seat's note of 08:56 on that carrier, by hand.
status: A SUPPLIED setting, chosen by this seat. What is held on two arms is four real numbers. A process is a
 real four by four table acting on them. Three places are counted: each arm, and the meeting, where the two
 numbers are added. THREE CALLS ARE IN THESE TYPES: C6, a two-part number; U2, numbers add and cancel, and a
 process respects that; U3, a count is a function of the number at the place alone.
statement: in words. Defined: Held: What two arms hold: the first arm's two parts, then the second arm's. Proc:
 A process on what two arms hold: a real table. arm₁: The number at the first arm. arm₂: The number at the
 second arm. meet: The number at the meeting: the two arms' numbers added. knockBoth: The common knock: the
 quarter turn of both arms' numbers. onArm₁: The first arm, as a table: what is held there, and nought at the
 second. onArm₂: The second arm, as a table. atMeeting: The meeting, as a table: its form on what is held is the
 sum of the squares of the two parts of the number at the meeting. effects: The effects. A process of the class,
 and then a count at an arm or at the meeting. readings: The readings. For each thing held, the unit's score
 times the form of a table on it. On an effect this is the count after the process, once the count is the
 weight. NoCountSeesTheCommonKnock: No count after a process sees the common knock. U1 in full: knock both arms,
 run any process of the class, and count at an arm or at the meeting; the count is what it would have been with
 no knock.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Star

set_option autoImplicit false

namespace APFSib.ChainJoined

open Matrix

/-- What two arms hold: the first arm's two parts, then the second arm's. -/
abbrev Held : Type := Fin 4 → ℝ

/-- A process on what two arms hold: a real table. -/
abbrev Proc : Type := Matrix (Fin 4) (Fin 4) ℝ

/-- The number at the first arm. -/
def arm₁ (v : Held) : ℝ × ℝ := (v 0, v 1)

/-- The number at the second arm. -/
def arm₂ (v : Held) : ℝ × ℝ := (v 2, v 3)

/-- The number at the meeting: the two arms' numbers added. -/
def meet (v : Held) : ℝ × ℝ := (v 0 + v 2, v 1 + v 3)

/-- The common knock: the quarter turn of both arms' numbers. -/
def knockBoth : Proc := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The first arm, as a table: what is held there, and nought at the second. -/
def onArm₁ : Proc := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The second arm, as a table. -/
def onArm₂ : Proc := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The meeting, as a table: its form on what is held is the sum of the squares of the two parts of the
number at the meeting. -/
def atMeeting : Proc := !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1]

/-- **The effects.** A process of the class, and then a count at an arm or at the meeting. -/
def effects (P : Set Proc) : Set Proc :=
  {e | ∃ p ∈ P, ∃ g ∈ ({onArm₁, onArm₂, atMeeting} : Set Proc), e = star p * g * p}

/-- **The readings.** For each thing held, the unit's score times the form of a table on it. On an effect this
is the count after the process, once the count is the weight. -/
def readings (c : ℝ) : Set (Proc → ℝ) :=
  {ω | ∃ w : Held, ω = fun a => c * (w ⬝ᵥ a *ᵥ w)}

/-- **No count after a process sees the common knock.** U1 in full: knock both arms, run any process of the
class, and count at an arm or at the meeting; the count is what it would have been with no knock. -/
def NoCountSeesTheCommonKnock (S : ℝ × ℝ → ℝ) (P : Set Proc) : Prop :=
  ∀ p ∈ P, ∀ w : Held,
    S (arm₁ (p *ᵥ (knockBoth *ᵥ w))) = S (arm₁ (p *ᵥ w)) ∧
    S (arm₂ (p *ᵥ (knockBoth *ᵥ w))) = S (arm₂ (p *ᵥ w)) ∧
    S (meet (p *ᵥ (knockBoth *ᵥ w))) = S (meet (p *ᵥ w))

end APFSib.ChainJoined
