/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_AxisOrderFamily
title: Data for a family of turn rules with three directions in which going straight on, a corner onto the next axis and a corner onto the axis before each carry their own whole number of times
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 12:06 HST (14:06 by his clock): "look at this more carefully", of this
 seat's question whether a way ever goes straight on (NOTE_derivation_pass_69_2026-11-19).
 Def_APFPaper6_CornerEveryRecord (pass 69, the axis of a heading); Def_APFPaper6_TheKeptRule3 (pass 67).
standing: SUPPLIED, and NOT ADOPTED. Bare data for comparing rules. It meets no declared form. No rule on
 file is changed by it.
statement: cornerNumF s r1 r2 h b is the number for going from the heading h to the heading b: s for
 straight on; r1 times (one and the corner's axis) when b lies along the axis next after that of h,
 taking the three axes in turn; r2 times the same when b lies along the axis before; nothing for turning
 straight back. pairTotal3F s r1 r2 is the pair total of pass 63 with those numbers.
-/
import Definitions.Def_APFPaper6_CornerEveryRecord
import Definitions.Def_APFPaper6_TheKeptRule3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The number from the heading `h` to the heading `b`: straight on `s`, a corner onto the next axis
`r1` times its eighth turn, a corner onto the axis before `r2` times it. -/
def cornerNumF (s r1 r2 : ℤ) (h b : Heading) : Num4 :=
  if b = h then ⟨s, 0, 0, 0⟩
  else if axisOf b = (axisOf h + 1) % 3 then along r1 r1 (cross (headVec h) (headVec b))
  else if axisOf b = (axisOf h + 2) % 3 then along r2 r2 (cross (headVec h) (headVec b))
  else ⟨0, 0, 0, 0⟩

/-- The pair total of pass 63 with those numbers. -/
def pairTotal3F (s r1 r2 : ℤ) : ℕ → (V3 → Heading → ℤ) → V3 → V3 → Heading → Heading → Num4
  | 0, f, a, b, h, g => if h = g ∧ a = b then ⟨f a h, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  | t + 1, f, a, b, h, g =>
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumF s r1 r2 h m)) (pairTotal3F s r1 r2 t f (stepTo3 a m) (stepTo3 b n) m n))
        (cornerNumF s r1 r2 g n)))

end APFPaper6.TurnRule3
