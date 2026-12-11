/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_CornerEveryRecord
title: Data for a turn rule in which a way never goes straight on: with two directions a corner at every record, with three a corner onto the next axis in turn, the corners carrying the numbers of passes 60 and 61
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 11:53 HST (13:53 by his clock): "proceed", to this seat's "I'll start on 1
 unless you point me elsewhere" (the four patterns that no longer fade with three directions).
 Def_APFPaper6_PairsOfWays and Def_APFPaper6_PairsOfWays3 (pass 63), whose headings, numbers and sums
 are used; Def_APFPaper6_LongWaves (pass 65), for the pair number of two patterns.
standing: SUPPLIED, and NOT ADOPTED. Bare data for a rule set beside the rule kept by the ruling of 11:32
 HST, to compare the two. It meets no declared form. No rule on file is changed by it.
statement: With two directions: sum2 adds over the two corners. pairTotalC is the pair total of pass 63
 when a way takes a corner at every record, left times (1, 1) or right times (1, -1), and never goes
 straight on. tableStepC is one record of that on a pattern at a place. With three directions: axisOf is
 the axis a heading lies along. cornerNumN h b is the number of pass 61 for the corner from h to b when b
 lies along the axis next after that of h, taking the three axes in turn, and nothing otherwise.
 pairTotal3N is the pair total of pass 63 with those numbers.
-/
import Definitions.Def_APFPaper6_PairsOfWays
import Definitions.Def_APFPaper6_PairsOfWays3
import Definitions.Def_APFPaper6_LongWaves

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The sum of a quantity over the two corners. -/
def sum2 (F : Move → ℤ × ℤ) : ℤ × ℤ :=
  ((F .left).1 + (F .right).1, (F .left).2 + (F .right).2)

/-- The pair total when a way takes a corner at every record. -/
def pairTotalC : ℕ → (ℤ × ℤ → Dir4 → ℤ) → ℤ × ℤ → ℤ × ℤ → Dir4 → Dir4 → ℤ × ℤ
  | 0, f, a, b, h, g => if h = g ∧ a = b then (f a h, 0) else (0, 0)
  | t + 1, f, a, b, h, g =>
    sum2 (fun m => sum2 (fun n =>
      gmul (gmul (gconj (moveNum m)) (moveNum n))
        (pairTotalC t f (stepTo a (moveDir m h)) (stepTo b (moveDir n g)) (moveDir m h) (moveDir n g))))

/-- One record of that rule on a pattern at a place: each heading gets the number of the heading a left
corner comes from times (1, 1), and of the heading a right corner comes from times (1, -1). -/
def tableStepC (x : Headings) : Headings where
  east := ((gmul (1, 1) x.south).1 + (gmul (1, -1) x.north).1,
    (gmul (1, 1) x.south).2 + (gmul (1, -1) x.north).2)
  north := ((gmul (1, 1) x.east).1 + (gmul (1, -1) x.west).1,
    (gmul (1, 1) x.east).2 + (gmul (1, -1) x.west).2)
  west := ((gmul (1, 1) x.north).1 + (gmul (1, -1) x.south).1,
    (gmul (1, 1) x.north).2 + (gmul (1, -1) x.south).2)
  south := ((gmul (1, 1) x.west).1 + (gmul (1, -1) x.east).1,
    (gmul (1, 1) x.west).2 + (gmul (1, -1) x.east).2)

end APFPaper6.TurnRule

namespace APFPaper6.TurnRule3

/-- The axis a heading lies along: nought, one or two. -/
def axisOf : Heading → ℕ
  | .px => 0
  | .mx => 0
  | .py => 1
  | .my => 1
  | .pz => 2
  | .mz => 2

/-- The number for the corner from `h` to `b` when `b` lies along the next axis in turn; else nothing. -/
def cornerNumN (h b : Heading) : Num4 :=
  if axisOf b = (axisOf h + 1) % 3 then cornerNum h b else ⟨0, 0, 0, 0⟩

/-- The pair total when a way takes a corner onto the next axis at every record. -/
def pairTotal3N : ℕ → (V3 → Heading → ℤ) → V3 → V3 → Heading → Heading → Num4
  | 0, f, a, b, h, g => if h = g ∧ a = b then ⟨f a h, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  | t + 1, f, a, b, h, g =>
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumN h m)) (pairTotal3N t f (stepTo3 a m) (stepTo3 b n) m n))
        (cornerNumN g n)))

end APFPaper6.TurnRule3
