/-!
# A rank-one home return of record-free ticks, with no import

Sib, 8 December 2026. A check file, beside the tree. No import line: core Lean only.

The tree's tick (row 492, `tickThrough`), written in the two complex parts of a place's
number, `a = r + i x` (with the axis) and `b = y + i z` (against it):
* the relay is `a' = a + i b`, `b' = a - i b`;
* the with-axis part at `p` is `i ^ L k (behind p)` times `a'` read at `behind p`;
* the against part at `p` is `i ^ (- L k p)` times `b'` read at `ahead p`.

Under the tube form's links, six ticks along the first, first, second, first, first and
second axes bring the joint home as the table `[[-2i, 0], [-2i, 0]]`. The against part
started at home comes home as nothing; the with-axis part comes home along one direction.
So the home block is of rank one, with no record kept and no knock.
-/

namespace SibFrameCheck

/-- A Gaussian integer. -/
structure G where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def G.add (u v : G) : G := ⟨u.re + v.re, u.im + v.im⟩
def G.sub (u v : G) : G := ⟨u.re - v.re, u.im - v.im⟩
def G.mulI (u : G) : G := ⟨-u.im, u.re⟩
def G.zero : G := ⟨0, 0⟩
def G.one : G := ⟨1, 0⟩

/-- `i` to the power `m`, `m` read modulo four. -/
def G.ipow (m : Int) (u : G) : G :=
  let k := Int.emod m 4
  if k = 0 then u else if k = 1 then u.mulI else if k = 2 then u.mulI.mulI
  else u.mulI.mulI.mulI

/-- A place of the grid. -/
structure P where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def ahead (k : Nat) (p : P) : P :=
  if k = 0 then ⟨p.x + 1, p.y, p.z⟩ else if k = 1 then ⟨p.x, p.y + 1, p.z⟩ else ⟨p.x, p.y, p.z + 1⟩
def behind (k : Nat) (p : P) : P :=
  if k = 0 then ⟨p.x - 1, p.y, p.z⟩ else if k = 1 then ⟨p.x, p.y - 1, p.z⟩ else ⟨p.x, p.y, p.z - 1⟩

/-- The tube form's links, as pass 248 typed them (`tubeLinks` of row 497). -/
def tube (k : Nat) (p : P) : Int :=
  if k = 1 ∧ Int.emod p.y 2 = 0 then Int.emod (Int.ediv (p.x + 1) 2) 4 else 0

/-- Nought links. -/
def nought (_ : Nat) (_ : P) : Int := 0

/-- The two parts at a place. -/
abbrev Pair := G × G

/-- The field after a word, the last tick first in the list. `s` is the start. -/
def run (L : Nat → P → Int) (s : P → Pair) : List Nat → P → Pair
  | [], p => s p
  | k :: w, p =>
    let q := run L s w (behind k p)
    let r := run L s w (ahead k p)
    (G.ipow (L k (behind k p)) (q.1.add q.2.mulI),
     G.ipow (-(L k p)) (r.1.sub r.2.mulI))

def home : P := ⟨0, 0, 0⟩

/-- The with-axis part one at home. -/
def eA (p : P) : Pair := if p = home then (G.one, G.zero) else (G.zero, G.zero)
/-- The against part one at home. -/
def eB (p : P) : Pair := if p = home then (G.zero, G.one) else (G.zero, G.zero)

/-- The word `0 0 1 0 0 1`, written last tick first. -/
def w6 : List Nat := [1, 0, 0, 1, 0, 0]

theorem with_axis_part_comes_home_as_minus_2i_on_both_parts :
    run tube eA w6 home = (⟨0, -2⟩, ⟨0, -2⟩) := by decide

theorem against_part_comes_home_as_nothing :
    run tube eB w6 home = (G.zero, G.zero) := by decide

/-- At nought links the same word brings both parts home, so its home block is not
of rank one there. -/
theorem at_nought_links_the_same_word_keeps_the_with_axis_part :
    run nought eA w6 home ≠ (G.zero, G.zero) := by decide

theorem at_nought_links_the_same_word_keeps_the_against_part :
    run nought eB w6 home ≠ (G.zero, G.zero) := by decide

end SibFrameCheck
