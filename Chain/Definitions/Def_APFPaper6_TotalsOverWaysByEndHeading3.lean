/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TotalsOverWaysByEndHeading3
title: Data for the grid with three directions: the total over the ways of a given number of records from a place and heading, each way's number times a whole number set by the place and the heading where it ends, under the rule with six headings whose corners are reversed; the same for ways that take one record of each kind in a list; and the number and the end of a way through one round of the rule now on file
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TheKeptRule3 (pass 67), whose corner numbers are used; Def_APFPaper6_AxisOrderFamily
 (2026-11-19), whose numbers for one record of a kind are used; Def_APFPaper6_PairsOfWays3, whose
 headings, hop and sum over the six headings this follows. The author, 2026-11-20 14:37 HST:
 "Yes", to "Shall I check next whether the same holds with three directions?"
standing: SUPPLIED. Bare data. It meets no declared form. No earlier definition is changed or removed.
statement: wayTotal3K t f a h is the total, over every way of t records that starts at the place a with
 the heading h, of the way's number times f at the place and heading where the way ends, where a way
 may go straight on or take any of the four corners at each record and a corner's number is its eighth
 turn reversed (cornerNumK). That rule held six numbers at a place; his ruling of 2026-11-19 13:31 HST
 withdrew six numbers at a place, so it is NOT the rule now on file. wayTotal3L ks f a h is the same
 for ways whose records are of the kinds listed in ks, the first record first: a kind is three whole
 numbers, for straight on, for a corner onto the next axis and for a corner onto the axis before
 (cornerNumF). The rule now on file takes (0, 1, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1), (0, 0, 1),
 (1, 0, 0) in turn: one round of six records.
 headX s, headY s, headZ s are the headings along the three axes with the sign s, plus for true.
 roundNum s0 s1 s2 s4 s5 is the number of the way through one round that starts with the heading along
 the first axis with sign s0, takes a corner onto the second axis with sign s1, a corner onto the third
 with sign s2, goes straight on, takes a corner back onto the second with sign s4, a corner back onto
 the first with sign s5, and goes straight on: the product of its four corner numbers, the latest on
 the left. roundEnd a s1 s2 s4 s5 is the place where that way ends, from the place a.
-/
import Definitions.Def_APFPaper6_AxisOrderFamily

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The total over the ways of `t` records from `a` with heading `h`, under the rule with six
headings and reversed corners: each way's number times `f` at the place and heading where it ends. -/
def wayTotal3K : ℕ → (V3 → Heading → ℤ) → V3 → Heading → Num4
  | 0, f, a, h => ⟨f a h, 0, 0, 0⟩
  | t + 1, f, a, h =>
    sum6 (fun m => qmul (wayTotal3K t f (stepTo3 a m) m) (cornerNumK h m))

/-- The total over the ways whose records are of the kinds in the list, first record first. -/
def wayTotal3L : List (ℤ × ℤ × ℤ) → (V3 → Heading → ℤ) → V3 → Heading → Num4
  | [], f, a, h => ⟨f a h, 0, 0, 0⟩
  | k :: ks, f, a, h =>
    sum6 (fun m => qmul (wayTotal3L ks f (stepTo3 a m) m) (cornerNumF k.1 k.2.1 k.2.2 h m))

/-- The heading along the first axis with the sign `s`: plus for true. -/
def headX (s : Bool) : Heading := if s then .px else .mx

/-- The heading along the second axis with the sign `s`. -/
def headY (s : Bool) : Heading := if s then .py else .my

/-- The heading along the third axis with the sign `s`. -/
def headZ (s : Bool) : Heading := if s then .pz else .mz

/-- The number of the way through one round of the rule now on file, by its signs: the product of
its four corner numbers, the latest on the left. -/
def roundNum (s0 s1 s2 s4 s5 : Bool) : Num4 :=
  qmul (cornerNumF 0 0 1 (headY s4) (headX s5))
    (qmul (cornerNumF 0 0 1 (headZ s2) (headY s4))
      (qmul (cornerNumF 0 1 0 (headY s1) (headZ s2)) (cornerNumF 0 1 0 (headX s0) (headY s1))))

/-- The place where that way ends, from the place `a`: six hops. -/
def roundEnd (a : V3) (s1 s2 s4 s5 : Bool) : V3 :=
  stepTo3 (stepTo3 (stepTo3 (stepTo3 (stepTo3 (stepTo3 a (headY s1)) (headZ s2)) (headZ s2))
    (headY s4)) (headX s5)) (headX s5)

end APFPaper6.TurnRule3
