/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TheKeptRule3
title: Data for the turn rule with three directions whose signs are set by going back: the number of a corner with every corner reversed, its pair total, a corner's number taken a whole number of times, and the table times its mirror for that
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 11:32 HST: "I rule yes, let’s get this corrected, get it into lean and
 discuss implications and next steps both to preserve work and to continue the research"
 (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19).
 Def_APFPaper6_PairsOfWays3 (pass 63), whose headings, numbers and sums are used.
standing: SUPPLIED. Bare data. It meets no declared form. The rule of pass 61 is not changed or removed by
 this file. That a number has four whole parts multiplied as quaternions are, and that later corners
 multiply on the left, are this seat's choices as in pass 61.
statement: cornerNumR r h b is the number for going from the heading h to the heading b when a corner's
 number is taken r times: one for straight on, r times (one and the corner's axis) for a corner, nothing
 for turning straight back. cornerNumK is that with r minus one: every corner reversed. pairTotal3K is
 the pair total of pass 63 with cornerNumK. gram3R r h g is the table times its mirror at the headings h
 and g: over every heading d, the mirror of the number from h to d times the number from g to d.
-/
import Definitions.Def_APFPaper6_PairsOfWays3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The number for going from the heading `h` to the heading `b`, a corner's number taken `r` times. -/
def cornerNumR (r : ℤ) (h b : Heading) : Num4 :=
  if dot (headVec h) (headVec b) = 0 then along r r (cross (headVec h) (headVec b)) else cornerNum h b

/-- The same with every corner reversed: the rule whose signs are set by going back. -/
def cornerNumK (h b : Heading) : Num4 := cornerNumR (-1) h b

/-- The pair total of pass 63 under the rule kept here. -/
def pairTotal3K : ℕ → (V3 → Heading → ℤ) → V3 → V3 → Heading → Heading → Num4
  | 0, f, a, b, h, g => if h = g ∧ a = b then ⟨f a h, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  | t + 1, f, a, b, h, g =>
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumK h m)) (pairTotal3K t f (stepTo3 a m) (stepTo3 b n) m n))
        (cornerNumK g n)))

/-- The table times its mirror, at two headings, with a corner's number taken `r` times. -/
def gram3R (r : ℤ) (h g : Heading) : Num4 :=
  sum6 (fun d => qmul (qconj (cornerNumR r h d)) (cornerNumR r g d))

end APFPaper6.TurnRule3
