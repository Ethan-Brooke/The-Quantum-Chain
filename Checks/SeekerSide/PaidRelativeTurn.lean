import ReadAfterService
import RelativeRead

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.ReadAfterService APFOne.RelativeRead

namespace APFOne.PaidRelativeTurn

def question (high : Bool) := if high then hiExpr else loExpr
def pick (high : Bool) (u : Outputs) := if high then u.1 else u.2

theorem question_reads (high : Bool) (s : St gTwo) :
    value (drawCell _ s.2 (question high)) = pick high (code s) := by
  cases high
  · have h := congrArg Prod.snd (reads_relative s)
    change (value (drawCell _ s.2 loExpr) || false) = _ at h
    simpa [question,pick] using h
  · have h := congrArg Prod.fst (reads_relative s)
    change (value (drawCell _ s.2 hiExpr) || false) = _ at h
    simpa [question,pick] using h

/-- Repeated second-place knocks are actual typed histories, beginning at a single state. -/
def history : Nat → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => .cons RelativeRecombination.secondKnock (history n)

theorem history_exact (n : Nat) (s v : St gTwo) :
    Executes step (history n) s v ↔ v = moved s 0 n := by
  induction n generalizing s with
  | zero => exact eq_comm
  | succ n ih =>
    have next : act RelativeRecombination.secondKnock s = RelativeRecombination.shifted s := by
      exact Prod.ext rfl (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).2
    have iter : moved (RelativeRecombination.shifted s) 0 n = moved s 0 (n+1) := rfl
    constructor
    · rintro ⟨_,⟨_,rfl⟩,run⟩
      rw [next] at run
      exact ((ih _).mp run).trans iter
    · rintro rfl
      exact ⟨_,⟨trivial,next.symm⟩,(ih _).mpr iter.symm⟩

def measured (p : V3) (high : Bool) (n : Nat) : Word Fr gTwo gTwo :=
  (history n).append (checkAndReturn p (question high))

theorem measured_bill (p : V3) (high : Bool) (n : Nat) :
    resource gTwo ⟨gTwo,measured p high n⟩ = resource gTwo (pKeepTwo p).val := by
  have sub : charge (history n) ⊆ resource gTwo (pKeepTwo p).val := by
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih =>
      apply Finset.union_subset _ ih
      intro r hr
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
      rw [ServingMotion.original_records]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change charge ((history n).append (checkAndReturn p (question high))) = _
  refine (charge_append _ _).trans ?_
  have b := check_bill p (question high)
  change charge (checkAndReturn p (question high)) = _ at b
  rw [b,Finset.union_eq_right.mpr sub]

/-- One fixed guarded test follows the literal server on every branch. Its response
is a coordinate of the relative turn; the matching branch restores the service endpoint. -/
theorem complete_reading (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (high : Bool) (n : Nat) :
    let x := moved s 0 n
    (InClass C gTwo s ⟨gTwo,measured p high n⟩ ↔ pick high (code x) = true) ∧
    (pick high (code x) = true → ∃ v, Executes step (measured p high n) s v ∧
      APFB01.physicalClass (InClass C gTwo) v = APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish x)) ∧
    resource gTwo ⟨gTwo,measured p high n⟩ = resource gTwo (pKeepTwo p).val := by
  let x := moved s 0 n
  have q := reads_after_full_service C hc p (question high) x paid
  have bit := (question_reads high (ServingMotion.finish x)).trans (congrArg (pick high) (finish_keeps_code x))
  have h := (history_exact n s x).mpr rfl
  have branch (yes : pick high (code x) = true) := (q.2.1).mpr (bit.trans yes)
  have bill := measured_bill p high n
  refine ⟨⟨?_,?_⟩,?_,bill⟩
  · rintro ⟨⟨v,r⟩,_⟩
    obtain ⟨t,arrives,tail⟩ := (executes_append step _ _ _ _).mp r
    have eq : t = x := (history_exact n s t).mp arrives
    subst t
    apply bit.symm.trans
    apply q.2.2.1.mp
    exact ⟨⟨_,tail⟩,q.2.2.2 ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩
  · intro yes
    exact ⟨⟨_,(executes_append step _ _ _ _).mpr ⟨x,h,branch yes⟩⟩,
      bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩
  · intro yes
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨x,h,branch yes⟩,q.1⟩

/-- Any one of the two fixed original phase-bit tests separates a half turn.
No need to recover a complete physical state to exclude a two-step response. -/
theorem half_turn_detected (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true)
    (ha : APFPaper5.K1.SideAndRing.held (readsCell (firstOf s.2)))
    (hb : APFPaper5.K1.SideAndRing.held (readsCell (secondOf s.2))) (high : Bool) (n : Nat) :
    InClass C gTwo s ⟨gTwo,measured p high (n+2)⟩ ↔
      ¬ InClass C gTwo s ⟨gTwo,measured p high n⟩ := by
  rw [(complete_reading C hc p s paid high (n+2)).1,(complete_reading C hc p s paid high n).1,
    relative_four s 0 n 2 ha hb]
  exact (by decide : ∀ (u : Outputs) (h : Bool),
    pick h (quarter^[2] u) = true ↔ ¬ pick h u = true) _ _

/-- One move on either side has the same fragment type and the same subsequent test. -/
def oneKnock (left : Bool) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators (if left then knockFirstWire else knockSecondWire))

def branch (s : St gTwo) (left : Bool) :=
  if left then moved s 1 0 else moved s 0 1

private theorem branch_step (s : St gTwo) (left : Bool) :
    act (oneKnock left) s = branch s left := by
  cases left
  · exact Prod.ext rfl (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).2
  · exact Prod.ext rfl (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).1

def oneThenRead (p : V3) (high left : Bool) : Word Fr gTwo gTwo :=
  .cons (oneKnock left) (checkAndReturn p (question high))

private theorem branch_bill (p : V3) (high left : Bool) :
    resource gTwo ⟨gTwo,oneThenRead p high left⟩ = resource gTwo (pKeepTwo p).val := by
  change keptFrag gTwo _ _ (oneKnock left) ∪ charge (checkAndReturn p (question high)) = _
  have b := check_bill p (question high)
  change charge (checkAndReturn p (question high)) = _ at b
  rw [b]
  apply Finset.union_eq_right.mpr
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
  rw [ServingMotion.original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)

private theorem branch_read (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (high left : Bool) :
    InClass C gTwo s ⟨gTwo,oneThenRead p high left⟩ ↔ pick high (code (branch s left)) = true := by
  let x := branch s left
  have present : x.1.1 (pairKey p) = true := by cases left <;> exact paid
  have q := reads_after_full_service C hc p (question high) x present
  have bit := (question_reads high (ServingMotion.finish x)).trans (congrArg (pick high) (finish_keeps_code x))
  have e := branch_step s left
  constructor
  · rintro ⟨⟨_,_,⟨_,rfl⟩,tail⟩,_⟩
    rw [e] at tail
    exact bit.symm.trans (q.2.2.1.mp ⟨⟨_,tail⟩,q.2.2.2 ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩)
  · intro yes
    have kt := (q.2.1).mpr (bit.trans yes)
    exact ⟨⟨_,x,⟨trivial,e.symm⟩,kt⟩,(branch_bill p high left) ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩

/-- Matched one-knock branches from one preparation, same complete server, same later
test and same bill. A single bit distinguishes which side was turned. -/
theorem matched_original_histories (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true)
    (ha : APFPaper5.K1.SideAndRing.held (readsCell (firstOf s.2)))
    (hb : APFPaper5.K1.SideAndRing.held (readsCell (secondOf s.2))) (high : Bool) :
    (∀ left : Bool, Executes step (Word.single (oneKnock left)) s (branch s left) ∧
      Executes step (pKeepTwo p).val.2 (branch s left) (ServingMotion.finish (branch s left)) ∧
      resource gTwo ⟨gTwo,oneThenRead p high left⟩ = resource gTwo (pKeepTwo p).val) ∧
    (InClass C gTwo s ⟨gTwo,oneThenRead p high false⟩ ↔
      ¬ InClass C gTwo s ⟨gTwo,oneThenRead p high true⟩) := by
  constructor
  · intro left
    have has : (branch s left).1.1 (pairKey p) = true := by cases left <;> exact paid
    exact ⟨⟨_,⟨trivial,(branch_step s left).symm⟩,rfl⟩,(ServingMotion.executes_iff p _ _).mpr ⟨has,rfl⟩,branch_bill p high left⟩
  · rw [branch_read C hc p s paid,branch_read C hc p s paid]
    change pick high (code (moved s 0 1)) = true ↔ ¬ pick high (code (moved s 1 0)) = true
    have e : code (moved s 0 1) = quarter^[2] (code (moved s 1 0)) :=
      (diagonal_invariant s 0 1 1 ha hb).symm.trans (relative_four s 1 0 2 ha hb)
    rw [e]
    exact (by decide : ∀ (u : Outputs) (h : Bool),
      pick h (quarter^[2] u) = true ↔ ¬ pick h u = true) _ _

#print axioms matched_original_histories

/-- Both rings can be settled on the same physical paired grid. -/
noncomputable def prepared (p : V3) : St gTwo :=
  ((occTwo p).1,(fun _ => marked,fun j =>
    if j.val == 1 || j.val == 4 || j.val == 7 || j.val == 10 || j.val == 13 || j.val == 16
    then marked else Form.blank))

theorem prepared_rings (p : V3) :
    APFPaper5.K1.SideAndRing.held (readsCell (firstOf (prepared p).2)) ∧
    APFPaper5.K1.SideAndRing.held (readsCell (secondOf (prepared p).2)) := by
  constructor <;> funext i <;> fin_cases i <;> rfl

noncomputable def alignment (C : NNReal) (hr : Respects C) (p : V3) : Retarget.Align C hr gTwo where
  carrier := APFB01.physicalClass (InClass C gTwo) (prepared p)
  carried := (alignTwo C hr p).carried
  active := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    rcases Finset.mem_insert.mp hd with eq | image
    · subst d
      exact decide_eq_true rfl
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp image
      fin_cases i <;> rfl

theorem at_scoped_occupant (C : NNReal) (hc : 1 ≤ C) (p : V3) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let a := alignment C hr p
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧ a.carrier = APFB01.physicalClass (InClass C gTwo) (prepared p) ∧
    a.carried = (alignTwo C hr p).carried ∧ pKeepTwo p ∈ Retarget.joints C hr gTwo a.carried ∧
    ∀ high n, (InClass C gTwo (prepared p) ⟨gTwo,measured p high (n+2)⟩ ↔
      ¬ InClass C gTwo (prepared p) ⟨gTwo,measured p high n⟩) ∧
      resource gTwo ⟨gTwo,measured p high n⟩ = resource gTwo (pKeepTwo p).val := by
  dsimp only
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  have prior := Retarget.field_transfer_from_pass223 C hc p (occTwo p).1.2
  have proposed := Retarget.transfer C hr gTwo (Retarget.alignment C hr p (occTwo p).1.2)
    (alignment C hr p) rfl prior.1
  have member := (Retarget.serves_every_representative C hc hr p (alignment C hr p) rfl (prepared p) rfl).1
  have paid : (prepared p).1.1 (pairKey p) = true := decide_eq_true rfl
  exact ⟨proposed,rfl,rfl,member,fun high n => ⟨half_turn_detected C hc p _ paid
    (prepared_rings p).1 (prepared_rings p).2 high n,measured_bill p high n⟩⟩

#print axioms history_exact
#print axioms complete_reading
#print axioms half_turn_detected
#print axioms at_scoped_occupant
end APFOne.PaidRelativeTurn
