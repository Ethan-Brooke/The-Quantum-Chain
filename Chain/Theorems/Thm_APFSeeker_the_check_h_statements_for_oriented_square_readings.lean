/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_check_h_statements_for_oriented_square_readings
title: Check h in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, CheckH143.lean and its original source and build records.
statement: Signed-flux preserving proper turns act transitively on the actual infinite native checkerboard.
-/
import Definitions.Def_APFSeeker_TheCheckHForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.CheckH143

open APFOne.TubesInSpace APFOne.TheHandOfAPlace

open Seeker.Incidence139

private theorem nearReduced (p : P) : Near p (reduced p) := by
  simp [Near, reduced, rep, residue, max_eq_left (Int.emod_nonneg p.1 (by decide : (4:ℤ) ≠ 0)),
    max_eq_left (Int.emod_nonneg p.2.1 (by decide : (4:ℤ) ≠ 0))]

private theorem nearSum {a b c d : P} (h : Near a b) (k : Near c d) :
    Near (vadd3 a c) (vadd3 b d) := by
  rcases h with ⟨hx,hy⟩
  rcases k with ⟨kx,ky⟩
  constructor
  · change (a.1+c.1)%4 = (b.1+d.1)%4
    rw [Int.add_emod,Int.add_emod b.1 d.1,hx,kx]
  · change (a.2.1+c.2.1)%4 = (b.2.1+d.2.1)%4
    rw [Int.add_emod,Int.add_emod b.2.1 d.2.1,hy,ky]

private theorem nearRot (d : Fin 8) {p q : P} (h : Near p q) :
    Near (rot (turn d) p) (rot (turn d) q) := by
  obtain ⟨hx,hy⟩ := h
  have nx : (-p.1)%4 = (-q.1)%4 := Int.ModEq.neg hx
  have ny : (-p.2.1)%4 = (-q.2.1)%4 := Int.ModEq.neg hy
  fin_cases d
  · exact ⟨hx,hy⟩
  · exact ⟨nx,ny⟩
  · exact ⟨nx,hy⟩
  · exact ⟨hx,ny⟩
  · exact ⟨ny,nx⟩
  · exact ⟨hy,nx⟩
  · exact ⟨ny,hx⟩
  · exact ⟨hy,hx⟩

private theorem nearImage (d : Fin 8) (n : Fin 3) {p q s t : P}
    (h : Near p q) (k : Near s t) :
    Near (imgLower (turn d) s n p) (imgLower (turn d) t n q) :=
  nearSum (nearSum (nearRot d h) k) ⟨rfl,rfl⟩

private theorem periodic (x y : ℤ) :
    Tube143.pattern false (x%4) (y%4) = Tube143.pattern false x y := by
  have delta (a b : ℤ) : Tube143.pattern false a b = cbLinks 1 ⟨a+1,b,0⟩ - cbLinks 1 ⟨a,b,0⟩ := rfl
  have e : (x%4+1)%4 = (x+1)%4 := by omega
  simp only [delta]
  simp [cbLinks,hcb,e]

private theorem nearFlux (n : Fin 3) {p q : P} (h : Near p q) :
    squareFlux cbLinks n p = squareFlux cbLinks n q := by
  have old : cbLinks = Patterns139.links (Tube143.pattern false) := (Tube143.nativeChecker false).symm
  rw [old,Patterns139.prescribed,Patterns139.prescribed,← periodic p.1 p.2.1,← periodic q.1 q.2.1,h.1,h.2]

/-- Each of the sixteen explicit motions preserves all three signed faces in a fundamental cell. -/
private theorem finiteKeep : ∀ (j : Fin 16) (n : Fin 3) (a b : Fin 4),
    let r := turn (which j)
    squareFlux cbLinks (axisImg r n) (imgLower r (move j) n (rep a b)) =
      (sgnImg r n : ZMod 4) * squareFlux cbLinks n (rep a b) := by decide +kernel

/-- The affine motions cover every ordered pair of vertex residues. -/
private theorem cover : ∀ (a b c d : Fin 4), ∃ j : Fin 16,
    Near (act (turn (which j)) (move j) (rep a b)) (rep c d) := by decide +kernel

/-- Signed-flux preserving proper turns act transitively on the actual infinite native checkerboard. -/
theorem checkerH3 : H3 (squareFlux cbLinks) := by
  intro p q
  obtain ⟨j,ok⟩ := cover (residue p.1) (residue p.2.1) (residue q.1) (residue q.2.1)
  let r := turn (which j)
  let t : P := (q.1-(rot r p).1, q.2.1-(rot r p).2.1, q.2.2-(rot r p).2.2)
  have sameMove : Near (act r (move j) p) (act r (move j) (reduced p)) :=
    nearSum (nearRot _ (nearReduced p)) ⟨rfl,rfl⟩
  have hit : Near (act r (move j) p) q := ⟨sameMove.1.trans (ok.1.trans (nearReduced q).1.symm),
    sameMove.2.trans (ok.2.trans (nearReduced q).2.symm)⟩
  obtain ⟨hx,hy⟩ := hit
  change ((rot r p).1+(move j).1)%4=q.1%4 at hx
  change ((rot r p).2.1+(move j).2.1)%4=q.2.1%4 at hy
  have nt : Near t (move j) := by dsimp [t,Near]; constructor <;> omega
  refine ⟨r,t,?_,?_⟩
  · intro n v
    have atSource := finiteKeep j n (residue v.1) (residue v.2.1)
    calc
      squareFlux cbLinks (axisImg r n) (imgLower r t n v) =
          squareFlux cbLinks (axisImg r n) (imgLower r (move j) n (reduced v)) :=
            nearFlux _ (nearImage _ _ (nearReduced v) nt)
      _ = (sgnImg r n : ZMod 4) * squareFlux cbLinks n (reduced v) := atSource
      _ = (sgnImg r n : ZMod 4) * squareFlux cbLinks n v := by rw [nearFlux n (nearReduced v)]
  · rcases q with ⟨x,y,z⟩
    simp [act,t,vadd3]

theorem both (rev : Bool) : H3 (squareFlux (Patterns139.links (Tube143.pattern rev))) := by
  cases rev
  · have h : Patterns139.links (Tube143.pattern false) = cbLinks := Tube143.nativeChecker false
    rw [h]; exact checkerH3
  · have h : squareFlux (Patterns139.links (Tube143.pattern true)) =
          fun n p => -squareFlux (Patterns139.links (Tube143.pattern false)) n p := by
        funext n p
        rw [Patterns139.prescribed,Patterns139.prescribed]
        by_cases k : n=2
        · simp only [if_pos k]
          change (-cbLinks 1 _)-(-cbLinks 1 _) = -(cbLinks 1 _-cbLinks 1 _)
          abel
        · simp [k]
    rw [h,Tube143.nativeChecker false]
    exact Global143.reversal checkerH3

end Seeker.CheckH143
