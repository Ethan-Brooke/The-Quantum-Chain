import ReadTiming

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.ServiceMemory APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RepairCapacity
open APFOne.RelativeRead APFOne.PaidRelativeTurn APFOne.QuarterCriterion APFOne.ReadTiming

namespace APFOne.ReadDelay

/-- Any finite number of native ring steps, without another knock of its input. -/
def delay : Nat → Word Fr gTwo gTwo
  | 0 => .nil _
  | k+1 => .cons FreeRedraw.fragment (delay k)

theorem delay_runs (k : Nat) (s : St gTwo) :
    Executes step (delay k) s (FreeRedraw.after^[k] s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ⟨_,⟨trivial,rfl⟩,ih (FreeRedraw.after s)⟩

theorem delay_free (k : Nat) : charge (delay k) = ∅ := by
  have h := FreeRedraw.empty_resource
  change keptFrag gTwo _ _ FreeRedraw.fragment ∪ ∅ = ∅ at h
  rw [Finset.union_empty] at h
  induction k with
  | zero => rfl
  | succ k ih =>
    change keptFrag gTwo _ _ FreeRedraw.fragment ∪ charge (delay k) = ∅
    rw [h,ih,Finset.empty_union]

/-- A settled ring is a fixed point at the level of every original mark cell. -/
private theorem fixed_cells (x : St gTwo) (h : APFPaper5.K1.SideAndRing.held (readsCell (secondOf x.2))) :
    ReturnTest.agrees (FreeRedraw.after x) x := by
  refine ⟨rfl,fun i => ?_,fun j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases j <;> first | rfl | exact congrFun h (0 : Fin 8) | exact congrFun h (1 : Fin 8) |
      exact congrFun h (2 : Fin 8) | exact congrFun h (3 : Fin 8) | exact congrFun h (4 : Fin 8) |
      exact congrFun h (5 : Fin 8) | exact congrFun h (6 : Fin 8) | exact congrFun h (7 : Fin 8)

private theorem any_delay (x : St gTwo) (k : Nat) (h : APFPaper5.K1.SideAndRing.held (readsCell (secondOf x.2))) :
    ReturnTest.agrees (FreeRedraw.after^[k] x) x := by
  induction k with
  | zero => exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have a := same_survivors_same_outcome FreeRedraw.word ih (FreeRedraw.executes _) (FreeRedraw.executes _)
    have b := fixed_cells x h
    exact ⟨a.1.trans b.1,fun i => (a.2.1 i).trans (b.2.1 i),fun j => (a.2.2 j).trans (b.2.2 j)⟩

def waiting (p : V3) (k : Nat) : Word Fr gTwo gTwo :=
  (history 2).append ((pKeepTwo p).val.2.append ((delay k).append displayWord))

def readAt (s : St gTwo) (k : Nat) :=
  report (FreeRedraw.after^[k] (ServingMotion.finish (moved s 0 2)))

theorem waiting_bill (p : V3) (k : Nat) :
    resource gTwo ⟨gTwo,waiting p k⟩ = resource gTwo (pKeepTwo p).val := by
  have d := (charge_append (delay k) displayWord).trans
    ((congrArg (fun z => z ∪ charge displayWord) (delay_free k)).trans (Finset.empty_union _))
  have read := later_bill p ActualRecombination.display
  have base : charge (history 2) ⊆ resource gTwo (pKeepTwo p).val :=
    Finset.union_subset (covered p knockSecondWire) (Finset.union_subset (covered p knockSecondWire) (Finset.empty_subset _))
  have paidRead : charge (pKeepTwo p).val.2 ∪ charge displayWord = resource gTwo (pKeepTwo p).val :=
    (charge_append ((pKeepTwo p).val.2 : Word Fr gTwo gTwo) displayWord).symm.trans read
  have tail := (charge_append ((pKeepTwo p).val.2 : Word Fr gTwo gTwo) ((delay k).append displayWord)).trans
    ((congrArg (fun z => charge (pKeepTwo p).val.2 ∪ z) d).trans paidRead)
  exact (charge_append (history 2) _).trans ((congrArg (fun z => charge (history 2) ∪ z) tail).trans
    (Finset.union_eq_right.mpr base))

private theorem finish_ring (x : St gTwo) :
    readsCell (secondOf (ServingMotion.finish x).2) = readsCell (secondOf x.2) := by
  let read : (Inside → Form) → APFPaper5.K1.SideAndRing.St := fun off =>
    (value (off 9),fun i => value (off ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩))
  change read ((ServingMotion.finish x).2.2) = read (x.2.2)
  exact congrArg read (funext (inside_through_service x))

private theorem fixed_report (C : NNReal) (x : St gTwo) (k : Nat)
    (h : APFPaper5.K1.SideAndRing.held (readsCell (secondOf x.2))) :
    reported (report (FreeRedraw.after^[k] (ServingMotion.finish x))) =
      reported (report (ServingMotion.finish x)) := by
  let u := ServingMotion.finish x
  have held : APFPaper5.K1.SideAndRing.held (readsCell (secondOf (ServingMotion.finish x).2)) := by
    rw [finish_ring]
    exact h
  have same := any_delay u k held
  have codes := phase_read_descends C (FreeRedraw.after^[k] u) u (ReturnTest.agree_gives_same_profile C _ _ same)
  exact (reads_relative (FreeRedraw.after^[k] u)).trans (codes.trans (reads_relative u).symm)

/-- An experiment may sample at any such delay. Its original declared output is
immune to *every finite delay* exactly in the four-step regime. -/
theorem all_delays_iff_four (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (high : Bool) :
    (∀ k, Executes step (waiting p k) s (readAt s k) ∧ InClass C gTwo s ⟨gTwo,waiting p k⟩ ∧
      resource gTwo ⟨gTwo,waiting p k⟩ = resource gTwo (pKeepTwo p).val) ∧
    ((∀ k, pick high (reported (readAt s k)) = pick high (reported (readAt s 0))) ↔
      servedPhase C s 4 ≠ servedPhase C s 2) := by
  let x := moved s 0 2
  let cut := ServingMotion.finish x
  have h := one_free_tick_selects_four C hc p s paid high
  constructor
  · intro k
    have run : Executes step (waiting p k) s (readAt s k) := by
      exact (executes_append step _ _ _ _).mpr ⟨_,(history_exact 2 s x).mpr rfl,
        (executes_append step _ _ _ _).mpr ⟨cut,(ServingMotion.executes_iff p x cut).mpr ⟨paid,rfl⟩,
        (executes_append step _ _ _ _).mpr ⟨_,delay_runs k cut,_,⟨trivial,rfl⟩,rfl⟩⟩⟩
    exact ⟨run,⟨⟨_,run⟩,(waiting_bill p k) ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,waiting_bill p k⟩
  · constructor
    · intro all
      apply h.2.1.mp
      have keep (v : St gTwo) : reported (FreeRedraw.after v) = reported v := rfl
      have noChange := congrArg (pick high) (keep (report cut))
      exact (all 1).trans noChange.symm
    · intro long k
      have settled := h.2.2.mp (h.2.1.mpr long)
      exact congrArg (pick high) (fixed_report C x k settled)

#print axioms delay_free
#print axioms all_delays_iff_four
end APFOne.ReadDelay
