/-
name: APFSib_WheelsInGearAndTheAnswerOfTheWholeThatSaysAString
title: Wheels in gear, and the answer of the whole that says a string
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, members in gear, Closet 88314f727, 22 December 2026, on the author's words to him of 18:43 on the rate of growth, "Think how many qbits there are"; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Wheel, before, gear: a wheel's place and whether it has just come round, the wheel before it, and how it goes on. digit, stand: what the wheels show when the count is m, and after
 so many steps. theAnswer: the answer of the whole that says a given string. wheels: the wheels, drawn as marks.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_CellsThatReadThemselvesAndOneOtherDrawnAsMarksOfThreeKinds
import Theorems.Thm_APFSib_cells_that_each_read_only_themselves_and_one_other_can_be_drawn_as_marks_with_a_fixed_number_of_marks_for_each_cell

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k n : ℕ}

section wheels

variable (b : ℕ) (hb : 1 ≤ b) (N : ℕ)

/-- A wheel's state: its place, and whether it has just come round. -/
abbrev Wheel : Type := Fin b × Bool

/-- The wheel before this one. The first has none, and is given itself. -/
def before (i : Fin N) : Fin N := ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

/-- A wheel goes on one place when the wheel before it has just come round. The first goes on at every step. -/
def gear (i : Fin N) (own other : Wheel b) : Wheel b :=
  if (i : ℕ) = 0 ∨ other.2 = true then (⟨(own.1 + 1) % b, Nat.mod_lt _ hb⟩, decide ((own.1 : ℕ) + 1 = b)) else (own.1, false)

/-- What wheel `i` shows when the count is `m`: the count's digit there, and whether the wheel has just come round. -/
def digit (i m : ℕ) : Wheel b := (⟨m / b ^ i % b, Nat.mod_lt _ hb⟩, decide (b ^ (i + 1) ∣ m))

/-- Where the wheels stand after `q` steps. Each shows a digit of the count, the later ones a step later. -/
def stand (q : ℕ) (i : Fin N) : Wheel b := digit b hb i (q + (N - i))

variable {N}

/-- The answer of the whole that says a given string. -/
noncomputable def theAnswer (w : Fin N → Fin k) : Fin (rings k N) := ((every_string N).2 (List.ofFn w) (List.length_ofFn)).choose

/-- **The wheels, drawn.** Each member has its wheel, and each wheel's places read as the member's answers. -/
noncomputable def wheels (N : ℕ) (r : Fin b → Fin k) : Marks (rings k N) :=
  cellMarks (before N) (gear b hb N) (stand b hb N 0) fun s => theAnswer fun i => r (s i).1

end wheels

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

end APFSib.ClosingOnTheOccupant
