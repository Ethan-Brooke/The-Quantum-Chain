import CoreTrial
set_option autoImplicit false
open Seeker.RingTest Seeker.Core APFOne.FamilyOnTheRing APFSib.UnitWays
open APFPaper5.K1.SideAndRing
namespace Seeker.Settled

def familyOf (x y : D) : Family := [(state x,state y),(state (rev x),state (J y))]

theorem familyPhase (x y : D) :
    readRun (familyOf x y) ↔ x = y ∨ x = rev y := by
  have held : ∀ c ∈ familyOf x y, APFPaper5.K1.SideAndRing.held c.1 ∧
      APFPaper5.K1.SideAndRing.held c.2 := by
    simp [familyOf,(stateFacts _).1]
  rw [fixedTrial _ held]
  simp only [cycle,aligned,second,onWire,familyOf,turn,List.map_cons,List.map_nil,advance,
    (stateFacts _).2.2,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
    exists_eq_left,heldWindow]
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  cases i <;> cases j <;> cases k <;> cases l <;> simp [J,rev,a]



def draws (x : D) : ℤ := (if x.1 then 1 else 0) + (if x.2 then 1 else 0)
def evenPair (x y : D) : Prop := (draws x + draws y) % 2 = 0

theorem exactPhase (x y : D) : evenPair x y ↔ x = y ∨ x = rev y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  unfold evenPair
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem sidePhase (z w : St) (hz : held z) (hw : held w) :
    z.1 = w.1 ↔ evenPair (readD z) (readD w) := by
  have sides (x y : D) : (state x).1 = (state y).1 ↔ evenPair x y := by
    rw [exactPhase]
    obtain ⟨i,j⟩ := x
    obtain ⟨k,l⟩ := y
    cases i <;> cases j <;> cases k <;> cases l <;> decide
  have h := sides (readD z) (readD w)
  rw [Seeker.Core.normal z hz,Seeker.Core.normal w hw] at h
  exact h

theorem originalPair (z w : St) (hz : held z) (hw : held w) :
    readRun (familyOf (readD z) (readD w)) ↔ z.1 = w.1 := by
  rw [familyPhase,sidePhase z w hz hw,exactPhase]

theorem turns (x y : D) :
    (evenPair (J x) (J y) ↔ evenPair x y) ∧
    (evenPair (J x) y ↔ ¬ evenPair x y) ∧
    (evenPair (rev x) y ↔ evenPair x y) ∧
    (evenPair (rev x) (J y) ↔ ¬ evenPair x y) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  unfold evenPair
  cases i <;> cases j <;> cases k <;> cases l <;> decide

def dot (x y : D) : ℤ :=
  APFMark.Inside.signZ x.1 * APFMark.Inside.signZ y.1 +
  APFMark.Inside.signZ x.2 * APFMark.Inside.signZ y.2

theorem dotMod (x y : D) : dot x y % 4 = (2 - 2*(draws x + draws y)) % 4 := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  cases i <;> cases j <;> cases k <;> cases l <;> decide

def score (d : Ctx2) (L : Family) := countOne overlapU (waysOf d) L
def mass (c : Ctx2) := draws (readD c.1) + draws (readD c.2)

theorem singletonScore (c d : Ctx2) :
    score d [c] = dot (readD c.1) (readD d.1) + dot (readD c.2) (readD d.2) := by
  have h : score d [c] = cross c d := by simp [score,countOne,cross]
  rw [h,crossSigns]
  rfl

theorem residue (c d : Ctx2) : score d [c] % 4 = (2*(mass c + mass d)) % 4 := by
  rw [singletonScore]
  have h := dotMod (readD c.1) (readD d.1)
  have k := dotMod (readD c.2) (readD d.2)
  unfold mass
  omega

theorem anyReference (c d : Ctx2) :
    score d [c] % 4 = 0 ↔ (evenPair (readD c.1) (readD c.2) ↔
      evenPair (readD d.1) (readD d.2)) := by
  rw [residue]
  unfold mass evenPair
  omega

theorem sameReference (z w r : St) :
    score (r,r) [(z,w)] % 4 = 0 ↔ readRun (familyOf (readD z) (readD w)) := by
  rw [anyReference,familyPhase]
  simp only [exactPhase, true_or, iff_true]

theorem summedAway (x y : D) (d : Ctx2) : score d (familyOf x y) % 4 = 2 := by
  have add : score d (familyOf x y) =
      score d [(state x,state y)] + score d [(state (rev x),state (J y))] := by
    simp [familyOf,score,countOne]
  rw [add]
  have h := residue (state x,state y) d
  have k := residue (state (rev x),state (J y)) d
  have f := (turns x y).2.2.2
  simp only [mass,(stateFacts _).2.1,evenPair] at h k f
  omega

end Seeker.Settled
