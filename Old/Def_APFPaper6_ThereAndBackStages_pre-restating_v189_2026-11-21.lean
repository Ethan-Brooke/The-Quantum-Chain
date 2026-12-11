/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_ThereAndBackStages
title: The pattern, and what is laid on it, after each of six records of the axes taken there and back, from a ramp of a two-part number on the first axis
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_ThereAndBack (pass 75); Def_APFPaper6_OneAxisRule (pass 74). The author's "Proceed" of
 2026-11-19 14:47 HST.
status: SUPPLIED. Worked out by a script (sandbox, /home/claude/gen76/stage.py) that runs the rule in
 symbols. Nothing rests on the script: each definition here is used by a theorem of
 Thm_APFPaper6_six_records_there_and_back that proves it is what one record makes of the one before.
statement: thereBackPattern k is the pattern whose strength rises along the ramp's direction after k
 records; thereBackLaid k is the fixed pattern laid on it. Records one and two are corners onto the next
 axis, three goes straight on, four and five are corners onto the axis before, six goes straight on. The
 pattern after three records is the pattern after two, and after six the pattern after five.
-/
import Definitions.Def_APFPaper6_ThereAndBack

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The rising pattern after one record there and back: on the two headings along the second axis. -/
def thereBackPattern1 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨a - d, b + c, b + c, a - d⟩,
    ⟨a + d, b - c, -b + c, -a - d⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- The rising pattern after two records there and back: on the two headings along the third axis. -/
def thereBackPattern2 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨2*(a - c), 2*(b - d), -2*(a - c), 2*(b - d)⟩,
    ⟨2*(a + c), 2*(b + d), 2*(a + c), -2*(b + d)⟩⟩

/-- The rising pattern after four records there and back: back on the two headings along the second axis. -/
def thereBackPattern4 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨4*(a - d), 4*(b + c), 4*(b + c), 4*(a - d)⟩,
    ⟨4*(a + d), 4*(b - c), -4*(b - c), -4*(a + d)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- The rising pattern after five records there and back: back on the two headings along the first axis: sixteen times the number started from. -/
def thereBackPattern5 (a b c d : ℤ) : Headings6 :=
  ⟨⟨16*a, 16*b, 0, 0⟩,
    ⟨0, 0, 16*c, -16*d⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- What is laid on the rising pattern after one record there and back. -/
def thereBackLaid1 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨2*(a - d)*(a*d - b*c), 2*(b + c)*(a*d - b*c), 2*(b + c)*(a*d - b*c), 2*(a - d)*(a*d - b*c)⟩,
    ⟨-2*(a + d)*(a*d - b*c), -2*(b - c)*(a*d - b*c), 2*(b - c)*(a*d - b*c), 2*(a + d)*(a*d - b*c)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- What is laid on the rising pattern after two records there and back. -/
def thereBackLaid2 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨4*(a^2*c - a*c^2 - a*d^2 + b^2*c), 4*(a^2*d + b^2*d - b*c^2 - b*d^2), -4*(a^2*c - a*c^2 - a*d^2 + b^2*c), 4*(a^2*d + b^2*d - b*c^2 - b*d^2)⟩,
    ⟨-4*(a^2*c + a*c^2 + a*d^2 + b^2*c), -4*(a^2*d + b^2*d + b*c^2 + b*d^2), -4*(a^2*c + a*c^2 + a*d^2 + b^2*c), 4*(a^2*d + b^2*d + b*c^2 + b*d^2)⟩⟩

/-- What is laid on the rising pattern after three records there and back. -/
def thereBackLaid3 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨4*(2*a^2*c + a*b*d - 2*a*c^2 - a*d^2 + b^2*c - b*c*d), 4*(a^2*d + a*b*c - a*c*d + 2*b^2*d - b*c^2 - 2*b*d^2), -4*(2*a^2*c + a*b*d - 2*a*c^2 - a*d^2 + b^2*c - b*c*d), 4*(a^2*d + a*b*c - a*c*d + 2*b^2*d - b*c^2 - 2*b*d^2)⟩,
    ⟨-4*(2*a^2*c + a*b*d + 2*a*c^2 + a*d^2 + b^2*c + b*c*d), -4*(a^2*d + a*b*c + a*c*d + 2*b^2*d + b*c^2 + 2*b*d^2), -4*(2*a^2*c + a*b*d + 2*a*c^2 + a*d^2 + b^2*c + b*c*d), 4*(a^2*d + a*b*c + a*c*d + 2*b^2*d + b*c^2 + 2*b*d^2)⟩⟩

/-- What is laid on the rising pattern after four records there and back. -/
def thereBackLaid4 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨16*(a^2*d - a*c^2 - a*d^2 + b^2*d), -16*(a^2*c + b^2*c + b*c^2 + b*d^2), -16*(a^2*c + b^2*c + b*c^2 + b*d^2), 16*(a^2*d - a*c^2 - a*d^2 + b^2*d)⟩,
    ⟨-16*(a^2*d + a*c^2 + a*d^2 + b^2*d), 16*(a^2*c + b^2*c - b*c^2 - b*d^2), -16*(a^2*c + b^2*c - b*c^2 - b*d^2), 16*(a^2*d + a*c^2 + a*d^2 + b^2*d)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- What is laid on the rising pattern after five records there and back. -/
def thereBackLaid5 (a b c d : ℤ) : Headings6 :=
  ⟨⟨-16*a*(a^2 + b^2 + 3*c^2 + 3*d^2), -16*b*(a^2 + b^2 + 3*c^2 + 3*d^2), 0, 0⟩,
    ⟨0, 0, -16*c*(3*a^2 + 3*b^2 + c^2 + d^2), 16*d*(3*a^2 + 3*b^2 + c^2 + d^2)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- What is laid on the rising pattern after six records there and back. -/
def thereBackLaid6 (a b c d : ℤ) : Headings6 :=
  ⟨⟨-32*a*(a^2 + b^2 + c^2 + d^2), -32*b*(a^2 + b^2 + c^2 + d^2), 0, 0⟩,
    ⟨0, 0, -32*c*(a^2 + b^2 + c^2 + d^2), 32*d*(a^2 + b^2 + c^2 + d^2)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

end APFPaper6.TurnRule3
