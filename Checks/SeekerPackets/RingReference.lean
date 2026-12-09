import RingScore
set_option autoImplicit false
namespace Seeker.RingTest
open APFOne.FamilyOnTheRing APFSib.UnitWays APFMark.Inside APFPaper6.TurnRule3
open APFPaper5.K1.SideAndRing

def arm (t : Tally) (u : D) := t (true,u)

-- A zero first heading has exactly the same multiplicity at opposite outputs.
theorem antipodal (t : Tally) (hr : (numT t).r = 0) (hx : (numT t).x = 0) :
    (fun u => arm t (rev u)) = arm t := by
  simp [numT,Fintype.sum_prod_type,numU,signZ] at hr hx
  funext u
  obtain ⟨i,j⟩ := u
  cases i <;> cases j <;> simp [arm,rev] <;> omega

-- No linearity or member-by-member implementation is required here.
theorem aloneStaysZero (k : (D → ℤ) → ℤ)
    (odd : ∀ m, k (fun u => m (rev u)) = -k m)
    (t : Tally) (hr : (numT t).r = 0) (hx : (numT t).x = 0) : k (arm t) = 0 := by
  have eq := odd (arm t)
  rw [antipodal t hr hx] at eq
  omega

theorem crossHeadingZero (u v : D) : overlapU (true,u) (false,v) = 0 := by rfl

-- A full held reference family. Its second heading cancels exactly.
def R : Family := [(state a,state a),(state a,state (rev a))]
def against (L : Family) : ℤ := countOne overlapU (tallyOf R) L
theorem againstEach (c : Ctx2) :
    against [c] = 2 * (signZ (c.1.2 3) + signZ (c.1.2 7)) := by
  have eq : against [c] = cross c (state a,state a) + cross c (state a,state (rev a)) := by
    simp [against,countOne,cross,R,tallyOf,mul_add,Finset.sum_add_distrib]
  rw [eq,crossSigns,crossSigns]
  have e : signZ ((state a).2 3) = 1 := rfl
  have e' : signZ ((state a).2 7) = 1 := rfl
  have f : signZ ((state (rev a)).2 3) = -1 := rfl
  have f' : signZ ((state (rev a)).2 7) = -1 := rfl
  rw [e,e',f,f']
  ring

theorem referenceReady : ready R ∧ N R = ⟨2,2,0,0⟩ := by
  have r (x : D) : readD (knock (state x)) = J (readD (state x)) := by
    rw [(stateFacts x).2.2, (stateFacts _).2.1, (stateFacts x).2.1]
  have nilN : N [] = ⟨0,0,0,0⟩ := by simp [N,numT,tallyOf]
  constructor
  · simp [ready,R,(stateFacts _).1,r]
  · rw [R,Ncons,Ncons,nilN]; rfl

def localMove (c : Ctx2) : Ctx2 :=
  (if 0 < against [c] then knock c.1 else c.1, c.2)
def tested (L : Family) := L.map localMove

theorem noPartnerNeeded (s t u : St) :
    (localMove (s,t)).1 = (localMove (s,u)).1 ∧ (localMove (s,t)).2 = t := by
  simp [localMove,againstEach]

theorem localValues : F.map (fun c => against [c]) = [4,-4] ∧
    G.map (fun c => against [c]) = [0,0] ∧ against F = 0 ∧ against G = 0 := by
  have eq (c d : Ctx2) : against [c,d] = against [c] + against [d] := by
    simp [against,countOne]
  simp only [F,G,List.map_cons,List.map_nil,eq,againstEach]
  decide

theorem referenceSplit :
    tested F = [(state b,state a),(state (rev a),state b)] ∧ tested G = G ∧
    countTwo overlapU (tested F) = 8 ∧ countTwo overlapU (tested G) = 4 := by
  have rule (x y : D) : localMove (state x,state y) =
      (if 0 < 2 * (signZ x.1 + signZ x.2) then state (J x) else state x, state y) := by
    have eq := (stateFacts x).2.1
    have r : (state x).2 3 = x.1 := congrArg Prod.fst eq
    have s : (state x).2 7 = x.2 := congrArg Prod.snd eq
    simp [localMove,againstEach,r,s,(stateFacts x).2.2]
  have f : tested F = [(state b,state a),(state (rev a),state b)] := by
    simp only [tested,F,List.map_cons,List.map_nil,rule]; rfl
  have g : tested G = G := by
    simp only [tested,G,List.map_cons,List.map_nil,rule]; rfl
  refine ⟨f,g,?_,?_⟩
  · rw [f,countPair]; simp only [crossSigns]; decide
  · rw [g]; exact sameTest.2.1

theorem noAggregatedTest (k : Num4 → ℤ) :
    ¬ ∀ L, ready L → countTwo overlapU (tested L) = k (N L) := by
  intro h
  have hf := h F inputsReady.1
  have hg := h G inputsReady.2
  rw [referenceSplit.2.2.1, outcomes.1] at hf
  rw [referenceSplit.2.2.2, outcomes.2.1] at hg
  omega

end Seeker.RingTest
