/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_CornersOfAnySize
title: Data for a turn rule with two directions in which every left corner carries one whole-number pair and every right corner another: the number from one heading to another, and the table times its mirror
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TheKeptRule (pass 67), whose sum over the four headings is used; Def_APFPaper6_PairsOfWays
 (pass 63); Def_APFPaper6_TurnRule (pass 60). The author, 2026-11-20 13:10 HST: "Both of your sentences are
 approved, let’s try to derive them and type the lead next".
standing: SUPPLIED. Bare data. It meets no declared form. No earlier definition is changed or removed.
statement: cornerLR L R h d is the number for going from the heading h to the heading d when every left
 corner carries the pair L and every right corner the pair R: one for straight on, L for the left, R for
 the right, nothing for turning straight back. gramLR L R h g is the table times its mirror at the
 headings h and g: over every heading d, the mirror of the number from h to d times the number from g
 to d. With L = (1, 1) and R = (-1, 1) these are the kept rule's own (typed in the theorem file).
-/
import Definitions.Def_APFPaper6_TheKeptRule

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The number for going from the heading `h` to the heading `d`, with one pair on every left corner
and one on every right corner. -/
def cornerLR (L R : ℤ × ℤ) (h d : Dir4) : ℤ × ℤ :=
  if d = h then (1, 0)
  else if d = moveDir Move.left h then L
  else if d = moveDir Move.right h then R
  else (0, 0)

/-- The table times its mirror, at two headings, for corners of any size. -/
def gramLR (L R : ℤ × ℤ) (h g : Dir4) : ℤ × ℤ :=
  sum4 (fun d => gmul (gconj (cornerLR L R h d)) (cornerLR L R g d))

end APFPaper6.TurnRule
