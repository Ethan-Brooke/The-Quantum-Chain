import Definitions.Def_APFOne_AFamilyOnSpencerBrownsRingContextsOfTwoRingsTheWaysEachHoldsTheTallyTheyHoldTheirCountsAndAFieldOfThem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/- Local research. No assertion of service, a physical controller, or charge.
   Integer outputs of a fixed member rule on the two pairs of ring outputs. -/
set_option autoImplicit false
namespace Seeker.RingTest
open APFOne.FamilyOnTheRing APFSib.UnitWays APFMark.Inside APFPaper6.TurnRule3
open APFPaper5.K1.SideAndRing
abbrev D := Bool × Bool
def readD (s : St) : D := (s.2 3, s.2 7)
def a : D := (false,false)
def b : D := (true,false)
def J (u : D) : D := (!u.2,u.1)
def rev (u : D) : D := (!u.1,!u.2)
def N (L : Family) := numT (tallyOf L)
def total (f : D → D → ℤ) (L : Family) : ℤ :=
  (L.map fun c => f (readD c.1) (readD c.2)).sum
def exchange (f : D → D → ℤ) : Prop :=
  ∀ x u y v, f x y + f u v = f x v + f u y
def oddBoth (f : D → D → ℤ) : Prop :=
  ∀ x y, f (rev x) (rev y) = -f x y
def dx (f : D → D → ℤ) (x : D) := f x a - f (rev x) a
def dy (f : D → D → ℤ) (y : D) := f a y - f a (rev y)
def part (g : D → ℤ) (r s : ℤ) := (g a - g b)*r + (g a + g b)*s
def lin (f : D → D → ℤ) (n : Num4) := part (dx f) n.r n.x + part (dy f) n.y n.z

theorem twoSigns (g : D → ℤ) (h : ∀ u, g (rev u) = -g u) (u : D) :
    2 * g u = part g (signZ u.1) (signZ u.2) := by
  have ha := h a
  have hb := h b
  obtain ⟨x,y⟩ := u
  cases x <;> cases y <;> simp [a,b,rev,part,signZ] at ha hb ⊢ <;> omega

theorem fourTimes (f : D → D → ℤ) (e : exchange f) (o : oddBoth f) (x y : D) :
    4 * f x y = part (dx f) (signZ x.1) (signZ x.2) +
      part (dy f) (signZ y.1) (signZ y.2) := by
  have rr : ∀ t, rev (rev t) = t := by intro t; simp [rev]
  rw [← twoSigns (dx f) (by intro t; unfold dx; rw [rr]; omega) x,
      ← twoSigns (dy f) (by intro t; unfold dy; rw [rr]; omega) y]
  have h := e x a y a
  have k := e (rev x) a (rev y) a
  have l := o x y
  unfold dx dy
  omega

theorem Ncons (c : Ctx2) (L : Family) :
    N (c :: L) = ⟨signZ (c.1.2 3) + (N L).r, signZ (c.1.2 7) + (N L).x,
      signZ (c.2.2 3) + (N L).y, signZ (c.2.2 7) + (N L).z⟩ := by
  have t : tallyOf (c :: L) = waysOf c + tallyOf L := by simp [tallyOf]
  unfold N
  rw [t]
  simp [numT, waysOf, single, add_mul, Finset.sum_add_distrib, ite_mul, numU]

theorem familyFactor (f : D → D → ℤ) (e : exchange f) (o : oddBoth f) (L : Family) :
    4 * total f L = lin f (N L) := by
  induction L with
  | nil => simp [N, total, tallyOf, numT, lin, part]
  | cons c L ih =>
    have t : total f (c::L) = f (readD c.1) (readD c.2) + total f L := by simp [total]
    rw [t, mul_add, ih, fourTimes f e o, Ncons]
    simp only [lin, part, readD]
    ring

theorem cannotSeparate (f : D → D → ℤ) (e : exchange f) (o : oddBoth f)
    (L M : Family) (h : N L = N M) : total f L = total f M := by
  have t := familyFactor f e o L
  rw [h, ← familyFactor f e o M] at t
  omega

end Seeker.RingTest
