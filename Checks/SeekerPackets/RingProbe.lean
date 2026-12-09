import RingDescent

/- Proposed counterfactual interaction on actual held rings.
   Existence of an admitted implementation of the cross-heading test is open. -/
set_option autoImplicit false
namespace Seeker.RingTest
open APFOne.FamilyOnTheRing APFSib.UnitWays APFMark.Inside APFPaper6.TurnRule3
open APFPaper5.K1.SideAndRing

-- The four settled rings, ordered by outputs 00, 10, 11, 01.
def state : D → St
  | (false,false) => (true, ![false,false,true,false,false,true,true,false])
  | (true,false) => (false, ![true,false,false,true,false,false,true,false])
  | (true,true) => (true, ![false,true,false,true,false,false,false,true])
  | (false,true) => (false, ![false,false,true,false,true,false,false,true])

theorem stateFacts (x : D) :
    held (state x) ∧ readD (state x) = x ∧ knock (state x) = state (J x) := by
  obtain ⟨r,s⟩ := x
  cases r <;> cases s <;> refine ⟨?_, rfl, Prod.ext rfl ?_⟩ <;>
    first | (unfold held; funext i; fin_cases i <;> rfl) | (funext i; fin_cases i <;> rfl)

-- Even the converse only needs two held contexts.
theorem factorIff (f : D → D → ℤ) (o : oddBoth f) :
    (∀ L M : Family, N L = N M → total f L = total f M) ↔ exchange f := by
  refine ⟨?_, fun e => cannotSeparate f e o⟩
  intro h x u y v
  have eq := h [(state x,state y),(state u,state v)] [(state x,state v),(state u,state y)] (by
    simp only [Ncons]
    rw [add_left_comm (signZ ((state y).2 3)) (signZ ((state v).2 3)),
        add_left_comm (signZ ((state y).2 7)) (signZ ((state v).2 7))])
  simpa [total, (stateFacts _).2.1] using eq

def F : Family := [(state a,state a),(state (rev a),state b)]
def G : Family := [(state b,state a),(state (rev b),state b)]
def flag (t : Tally) (y : D) : Bool := decide (t (true,y) ≠ 0)
def move (t : Tally) (c : Ctx2) : Ctx2 :=
  (c.1, if flag t (readD c.2) then knock c.2 else c.2)
def run (L : Family) : Family := L.map (move (tallyOf L))
def shift (t : Tally) (w : UWay) : UWay :=
  if !w.1 && flag t w.2 then knockU w else w

theorem commonFrame (t : Tally) (w : UWay) :
    shift (knockT t) (knockU w) = knockU (shift t w) := by
  obtain ⟨h,x,y⟩ := w
  simp [shift,flag,knockT,knockU]
  split <;> rfl

def ready (L : Family) := ∀ c ∈ L, held c.1 ∧ held c.2 ∧ readD (knock c.2) = J (readD c.2)
theorem inputsReady : ready F ∧ ready G := by
  have r (x : D) : readD (knock (state x)) = J (readD (state x)) := by
    rw [(stateFacts x).2.2, (stateFacts _).2.1, (stateFacts x).2.1]
  simp [ready,F,G,(stateFacts _).1,r]

theorem push (t : Tally) (L : Family) (h : ready L) (v : UWay) :
    tallyOf (L.map (move t)) v = ∑ w, tallyOf L w * single (shift t w) v := by
  induction L with
  | nil => simp [tallyOf]
  | cons c L ih =>
    have e := (h c (by simp)).2.2
    have i := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have tc (z : Ctx2) (l : Family) : tallyOf (z :: l) = waysOf z + tallyOf l := by simp [tallyOf]
    rw [List.map_cons, tc, Pi.add_apply, i, tc]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    change single (true,readD c.1) v + single (false,readD (if flag t (readD c.2) then knock c.2 else c.2)) v =
      ∑ w, (single (true,readD c.1) w + single (false,readD c.2) w) * single (shift t w) v
    simp only [single, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    cases ht : flag t (readD c.2) <;> simp [shift,ht,e,J,knockU]

theorem pairingFree (L M : Family) (hl : ready L) (hm : ready M) (h : tallyOf L = tallyOf M) :
    tallyOf (run L) = tallyOf (run M) := by
  funext v
  unfold run
  rw [push _ _ hl, push _ _ hm, h]

theorem outcomes :
    N F = ⟨0,0,0,2⟩ ∧ N G = ⟨0,0,0,2⟩ ∧
    run F = [(state a,state b),(state (rev a),state b)] ∧
    run G = [(state b,state a),(state (rev b),state (rev a))] ∧
    N (run F) = ⟨0,0,-2,2⟩ ∧ N (run G) = ⟨0,0,0,0⟩ := by
  have f : run F = [(state a,state b),(state (rev a),state b)] := by
    change [(state a,knock (state a)),(state (rev a),state b)] = _
    rw [(stateFacts a).2.2]; rfl
  have g : run G = [(state b,state a),(state (rev b),state (rev a))] := by
    change [(state b,state a),(state (rev b),knock (state b))] = _
    rw [(stateFacts b).2.2]; rfl
  have nilN : N [] = ⟨0,0,0,0⟩ := by simp [N,numT,tallyOf]
  refine ⟨?_, ?_, f, g, ?_, ?_⟩
  · simp only [F,Ncons,nilN]; rfl
  · simp only [G,Ncons,nilN]; rfl
  · rw [f,Ncons,Ncons,nilN]; rfl
  · rw [g,Ncons,Ncons,nilN]; rfl

end Seeker.RingTest
