import RingReference
set_option autoImplicit false
namespace Seeker.RingTest
open APFOne.FamilyOnTheRing APFSib.UnitWays APFMark.Inside APFPaper6.TurnRule3
open APFPaper5.K1.SideAndRing LawsOfForm

def slot : D → Fin 8
  | (false,false) => 5
  | (true,false) => 0
  | (true,true) => 1
  | (false,true) => 4

-- Only the equations of the installed eightStep circuit enter here.
theorem existingMarks (z : St) (hz : held z) (u : D) :
    z.2 (slot u) = true ↔ readD z = u := by
  obtain ⟨i,s⟩ := z
  have hs : eightStep i s = s := hz
  have h0 : nor2 i (s 7) = s 0 := congrFun hs 0
  have h1 : nor2 (s 0) (s 2) = s 1 := congrFun hs 1
  have h2 : nor2 (s 0) (s 3) = s 2 := congrFun hs 2
  have h3 : nor2 (s 2) (s 4) = s 3 := congrFun hs 3
  have h4 : nor2 i (s 6) = s 4 := congrFun hs 4
  have h5 : nor2 (s 4) (s 3) = s 5 := congrFun hs 5
  have h6 : nor2 (s 1) (s 7) = s 6 := congrFun hs 6
  have h7 : nor2 (s 6) (s 5) = s 7 := congrFun hs 7
  clear hs hz
  unfold nor2 at *
  obtain ⟨p,q⟩ := u
  cases p <;> cases q <;> simp only [readD,slot,Prod.mk.injEq] <;> grind

def refFamily (u : D) : Family := [(state u,state u),(state u,state (rev u))]
def relative (u : D) (c : Ctx2) := countOne overlapU (tallyOf (refFamily u)) [c]

theorem existingGuard (u : D) (c : Ctx2) (hc : held c.1) :
    0 < relative u c ↔ c.1.2 (slot u) = true := by
  rw [existingMarks _ hc]
  have eq : relative u c = cross c (state u,state u) + cross c (state u,state (rev u)) := by
    simp [relative,countOne,cross,refFamily,tallyOf,mul_add,Finset.sum_add_distrib]
  have r (v : D) : (state v).2 3 = v.1 := congrArg Prod.fst (stateFacts v).2.1
  have s (v : D) : (state v).2 7 = v.2 := congrArg Prod.snd (stateFacts v).2.1
  rw [eq,crossSigns,crossSigns]
  simp only [r,s,readD]
  generalize c.1.2 3 = i
  generalize c.1.2 7 = j
  generalize c.2.2 3 = k
  generalize c.2.2 7 = l
  obtain ⟨p,q⟩ := u
  cases p <;> cases q <;> cases i <;> cases j <;> simp [rev,signZ] <;> omega

theorem tapFive (c : Ctx2) (hc : held c.1) :
    localMove c = (if c.1.2 5 then knock c.1 else c.1, c.2) := by
  have e : 0 < against [c] ↔ c.1.2 5 = true := existingGuard a c hc
  simp only [localMove,e]

def respond (u : D) (z : St) := if z.2 (slot u) then knock z else z
theorem rotateTogether (u x : D) :
    respond (J u) (knock (state x)) = knock (respond u (state x)) := by
  have e (v y : D) : respond v (state y) = if y = v then state (J y) else state y := by
    simp [respond, existingMarks _ (stateFacts y).1, (stateFacts y).2.1, (stateFacts y).2.2]
  have jj : J x = J u ↔ x = u := by simp [J,Prod.ext_iff,and_comm]
  rw [(stateFacts x).2.2,e,e]
  simp only [jj]
  split <;> exact (stateFacts _).2.2.symm

theorem fixedTapFailsAndMerges :
    respond a (knock (state a)) ≠ knock (respond a (state a)) ∧
    state a ≠ state b ∧ respond a (state a) = respond a (state b) := by
  have r : respond a (state a) = state b := (stateFacts a).2.2
  have s : respond a (state b) = state b := rfl
  have k : knock (state a) = state b := (stateFacts a).2.2
  rw [k,r,s,(stateFacts b).2.2]
  refine ⟨?_,?_,rfl⟩ <;> intro h <;> have z := congrArg readD h <;>
    simp only [(stateFacts _).2.1] at z <;> revert z <;> decide

end Seeker.RingTest
