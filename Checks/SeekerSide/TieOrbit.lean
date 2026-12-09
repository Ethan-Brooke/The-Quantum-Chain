import GateSymmetry
import OneGateFormation
import Source224
import Mathlib.Dynamics.PeriodicPts.Defs

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open APFPaper6.TurnRule3 APFMark.Inside APFOne.ServiceMemory APFOne.TurnWriter
open APFOne.OccupiedFlight APFOne.RelativeRead APFOne.PaidRelativeTurn APFOne.QuarterCriterion
open APFPaper1.RecordOccupant APFB06.ByTheTie APFOne.ByTheTie APFOne.GateSymmetry

namespace APFOne.TieOrbit

abbrev gridAssignments (p : V3) := allowed (foundInTurn (jointAtTheTie p)) theTie

private abbrev K := APFPaper5.K1.SideAndRing.knock
private abbrev ring (s : St gTwo) := readsCell (secondOf s.2)

/-- Gate numbers are local to the second ring. The two slots have original
two-way assignment type. Their order affects no opposition predicate. -/
def assignment (z : RingState) : Two := fun i => if i = 0 then z.2 2 else z.2 3

/-- Every value is taken from an actual complete-service endpoint after two
original knocks and then n more original knocks from the one preparation. -/
def sample (s : St gTwo) (n : Nat) := assignment (ring (ServingMotion.finish (moved s 0 (n + 2))))
def obtainable (s : St gTwo) : Set Two := Set.range (sample s)

private theorem sample_eq (s : St gTwo) (n : Nat) :
    sample s n = assignment (K^[n] (two (ring s))) := by
  let x := moved s 0 (n+2)
  have serv (v : St gTwo) : ring (ServingMotion.finish v) = ring v := by
    let f : (Inside → LawsOfForm.Form) → RingState := fun t =>
      (LawsOfForm.value (t 9),fun i => LawsOfForm.value (t ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩))
    change f ((ServingMotion.finish v).2.2) = f (v.2.2)
    exact congrArg f (funext (inside_through_service v))
  have knocks := (congrArg readsCell (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 (n+2) s.2).2).trans
    (knocks_given_the_cell_read_as_the_archives_knocks (n+2) _)
  change assignment (ring (ServingMotion.finish x)) = _
  have k : ring x = K^[n+2] (ring s) := knocks
  exact congrArg assignment ((serv x).trans (k.trans (Function.iterate_add_apply K n 2 (ring s))))

private def image4 (v : RingBasin.Packed) (x : Two) :=
  ∃ i : Fin 4, assignment (RingBasin.decode (RingBasin.step^[i.val] v)) = x

private instance (v : RingBasin.Packed) (x : Two) : Decidable (image4 v x) := by
  unfold image4
  infer_instance

private theorem iterate_decode (n : Nat) (v : RingBasin.Packed) :
    RingBasin.decode (RingBasin.step^[n] v) = K^[n] (RingBasin.decode v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',RingBasin.decode_step,ih]

private def entered (s : St gTwo) := RingBasin.step (RingBasin.step (RingBasin.encode (ring s)))

private theorem entered_eq (s : St gTwo) : RingBasin.decode (entered s) = two (ring s) := by
  simp only [entered,RingBasin.decode_step,RingBasin.decode_encode,two]

private theorem sampled_iff (s : St gTwo) (x : Two) :
    x ∈ obtainable s ↔ image4 (entered s) x := by
  have e := entered_eq s
  have period : Function.IsPeriodicPt K 4 (two (ring s)) := (RingBasin.after_two (ring s)).1
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨⟨n % 4,Nat.mod_lt n (by decide)⟩,?_⟩
    rw [iterate_decode,e,sample_eq]
    exact congrArg assignment (period.iterate_mod_apply n)
  · rintro ⟨i,h⟩
    refine ⟨i.val,?_⟩
    rw [iterate_decode,e] at h
    exact (sample_eq s i.val).trans h

private def asTwo (a b : Bool) : Two := fun i => if i = 0 then a else b

private theorem pair_exhaust (x : Two) : asTwo (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

private theorem finite_image (s : St gTwo) (x : Two) :
    let v := entered s
    (RingBasin.settledCode v = true → (image4 v x ↔ x 1 = !(x 0))) ∧
    (RingBasin.settledCode v = false →
      (image4 v x ↔ x = assignment (RingBasin.decode v)) ∧
      (assignment (RingBasin.decode v)) 0 = (assignment (RingBasin.decode v)) 1) := by
  have table : ∀ d : Bool, ∀ m : Fin 256, ∀ a b : Bool,
      let v : RingBasin.Packed := (d,BitVec.ofNat 8 m.val)
      let y := asTwo a b
      (RingBasin.settledCode v || RingBasin.shortCode v) = true →
      (RingBasin.settledCode v = true → (image4 v y ↔ y 1 = !(y 0))) ∧
      (RingBasin.settledCode v = false →
        (image4 v y ↔ y = assignment (RingBasin.decode v)) ∧
        (assignment (RingBasin.decode v)) 0 = (assignment (RingBasin.decode v)) 1) := by decide +kernel
  let v := entered s
  have terminal : (RingBasin.settledCode v || RingBasin.shortCode v) = true :=
    RingBasin.terminal_cases (RingBasin.encode (ring s))
  simpa [v,pair_exhaust] using
    table v.1 ⟨v.2.toNat,v.2.isLt⟩ (x 0) (x 1) (by simpa using terminal)

private theorem selection (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    servedPhase C s 4 ≠ servedPhase C s 2 ↔ RingBasin.settledCode (entered s) = true := by
  rw [RingBasin.count_test_iff_held,entered_eq,held_iff_asymmetry_survives]
  exact physical_four_iff_survives C hc p s paid

/-- All and only the tie assignments are obtainable on a four-step preparation.
In the short case just one equal assignment is obtainable for all further
knocks. In particular the alternative to exact coverage has no overlap. -/
theorem classify (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    (servedPhase C s 4 ≠ servedPhase C s 2 → obtainable s = gridAssignments p) ∧
    (servedPhase C s 4 = servedPhase C s 2 →
      ∃ x : Two, x 0 = x 1 ∧ obtainable s = {x} ∧ Disjoint (obtainable s) (gridAssignments p)) := by
  have h := selection C hc p s paid
  constructor
  · intro long
    ext x
    exact (sampled_iff s x).trans (((finite_image s x).1 (h.mp long)).trans
      (found_in_turn_at_the_tie_iff p x).symm)
  · intro same
    have no : RingBasin.settledCode (entered s) = false := by
      cases val : RingBasin.settledCode (entered s)
      · rfl
      · exact ((h.mpr val) same).elim
    let v := assignment (RingBasin.decode (entered s))
    have eqSet : obtainable s = {v} := by
      ext x
      exact (sampled_iff s x).trans (((finite_image s x).2 no).1)
    have equal : v 0 = v 1 := ((finite_image s v).2 no).2
    refine ⟨v,equal,eqSet,?_⟩
    rw [eqSet,Set.disjoint_singleton_left]
    intro contra
    have opp := (found_in_turn_at_the_tie_iff p v).mp contra
    rw [←equal] at opp
    cases b : v 0 <;> simp [b] at opp

/-- One gate with two genuinely accessible sides on this one native orbit is
necessary and sufficient. Either choice of the gate works. -/
theorem open_gate_iff_four (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (i : Fin 2) :
    (∀ b : Bool, ∃ x ∈ obtainable s, x i = b) ↔ servedPhase C s 4 ≠ servedPhase C s 2 := by
  obtain ⟨full,short⟩ := classify C hc p s paid
  constructor
  · intro h eq
    obtain ⟨v,_,single,_⟩ := short eq
    obtain ⟨x,hx,a⟩ := h false
    obtain ⟨y,hy,b⟩ := h true
    rw [single,Set.mem_singleton_iff] at hx hy
    exact Bool.noConfusion ((hx ▸ a).symm.trans (hy ▸ b))
  · intro long b
    rw [full long]
    let x : Two := fun j => if j = i then b else !b
    refine ⟨x,(found_in_turn_at_the_tie_iff p x).mpr ?_,by simp [x]⟩
    fin_cases i <;> cases b <;> rfl

/-- Even one overlap (soundness at one permissible sample) implies exact
two-sided coverage. Conversely exact transfer has witnesses at both sides. -/
theorem one_overlap_iff_exact (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    ((obtainable s ∩ gridAssignments p).Nonempty ↔ servedPhase C s 4 ≠ servedPhase C s 2) ∧
    (obtainable s ⊆ gridAssignments p ↔ servedPhase C s 4 ≠ servedPhase C s 2) ∧
    (obtainable s = gridAssignments p ↔ servedPhase C s 4 ≠ servedPhase C s 2) := by
  obtain ⟨full,short⟩ := classify C hc p s paid
  have existsSample : (obtainable s).Nonempty := ⟨sample s 0,0,rfl⟩
  have overlap : (obtainable s ∩ gridAssignments p).Nonempty ↔ servedPhase C s 4 ≠ servedPhase C s 2 := by
    constructor
    · rintro ⟨x,hs,hg⟩ eq
      obtain ⟨_,_,_,dj⟩ := short eq
      exact Set.disjoint_left.mp dj hs hg
    · intro long
      obtain ⟨x,hx⟩ := existsSample
      exact ⟨x,hx,full long ▸ hx⟩
  have subset : obtainable s ⊆ gridAssignments p ↔ servedPhase C s 4 ≠ servedPhase C s 2 := by
    constructor
    · intro sub
      obtain ⟨x,hx⟩ := existsSample
      exact overlap.mp ⟨x,hx,sub hx⟩
    · exact fun long => (full long).le
  exact ⟨overlap,subset,⟨fun eq => subset.mp eq.le,full⟩⟩

/-- The conditional gate-side transfer has the source's exact original
joint-by-the-tie form, including rawness on every proper subfamily. -/
def orbitAllows (s : St gTwo) : Unit → Two → Prop := fun _ x => x ∈ obtainable s

private theorem allowed_orbit (s : St gTwo) : allowed (orbitAllows s) theTie = obtainable s := by
  ext x
  exact ⟨fun hx => hx () (Finset.mem_singleton_self _),fun hx _ _ => hx⟩

theorem native_no_side_iff_four (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (i : Fin 2) :
    NoSide sideOfWay (orbitAllows s) theTie i ↔ servedPhase C s 4 ≠ servedPhase C s 2 := by
  rw [← open_gate_iff_four C hc p s paid i]
  change ((∃ x ∈ allowed (orbitAllows s) theTie, x i = true) ∧
    (∃ y ∈ allowed (orbitAllows s) theTie, y i = false)) ↔ _
  rw [allowed_orbit]
  exact ⟨fun h b => by cases b; exact h.2; exact h.1,fun h => ⟨h true,h false⟩⟩

theorem native_wholly_joint_iff_four (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    WhollyJointByTheTie sideOfWay (orbitAllows s) theTie Finset.univ (differ sideOfWay 0 1) ↔
    servedPhase C s 4 ≠ servedPhase C s 2 := by
  constructor
  · intro h
    exact (native_no_side_iff_four C hc p s paid 0).mp (h.1.2.2.2 0 (Finset.mem_univ _))
  · intro long
    have e := (classify C hc p s paid).1 long
    have predicates : orbitAllows s = foundInTurn (jointAtTheTie p) := by
      funext r x
      apply propext
      change x ∈ obtainable s ↔ _
      rw [e]
      exact ⟨fun hx => hx r (by cases r; exact Finset.mem_singleton_self _),fun hx y _ => by
        cases r; cases y; exact hx⟩
    rw [predicates]
    exact what_can_be_found_in_turn_from_the_tie_is_wholly_joint_by_the_tie p

open APFPaper1.Continuation

/-- The complete word at each sample uses the exact original three records.
No pricing of a new grid-to-gate interface is hidden in the set equality. -/
theorem sampled_service (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (n : Nat) :
    let w := (history (n+2)).append (pKeepTwo p).val.2
    let y := ServingMotion.finish (moved s 0 (n+2))
    Executes step w s y ∧ InClass C gTwo s ⟨gTwo,w⟩ ∧
      resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo p).val ∧ sample s n = assignment (ring y) := by
  let k := n+2
  have run := (executes_append step (history k) (pKeepTwo p).val.2 s _).mpr
    ⟨_,(history_exact k s (moved s 0 k)).mpr rfl,
      (ServingMotion.executes_iff p (moved s 0 k) _).mpr ⟨paid,rfl⟩⟩
  have sub : charge (history k) ⊆ resource gTwo (pKeepTwo p).val := by
    have known := measured_bill p true k
    change charge ((history k).append _) = _ at known
    intro r mem
    rw [←known,charge_append]
    exact Finset.mem_union_left _ mem
  have bill : resource gTwo ⟨gTwo,(history k).append (pKeepTwo p).val.2⟩ = resource gTwo (pKeepTwo p).val :=
    (charge_append (history k) (pKeepTwo p).val.2).trans (Finset.union_eq_right.mpr sub)
  exact ⟨run,⟨⟨_,run⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill,rfl⟩

/-- Transfer can succeed or fail after genuine pair formation on the identical
occupied grid and complete server. The source grid's joint relation holds in both. -/
theorem matched_transfer (C : NNReal) (hc : 1 ≤ C) (p : V3) (seed : Bool) :
    let y := ServingMotion.finish (OneGateFormation.target p seed)
    WhollyJointByTheTie sideOfWay (foundInTurn (jointAtTheTie p)) theTie Finset.univ
      (differ sideOfWay 0 1) ∧
    (obtainable y = gridAssignments p ↔ seed = true) ∧
    (WhollyJointByTheTie sideOfWay (orbitAllows y) theTie Finset.univ (differ sideOfWay 0 1) ↔ seed = true) := by
  let y := ServingMotion.finish (OneGateFormation.target p seed)
  have paid : y.1.1 (pairKey p) = true := decide_eq_true rfl
  have h := (OneGateFormation.after_complete_service C hc p seed).2.2
  exact ⟨what_can_be_found_in_turn_from_the_tie_is_wholly_joint_by_the_tie p,
    ((one_overlap_iff_exact C hc p y paid).2.2).trans h,(native_wholly_joint_iff_four C hc p y paid).trans h⟩

#print axioms native_no_side_iff_four
#print axioms native_wholly_joint_iff_four
#print axioms sampled_service
#print axioms matched_transfer
#print axioms classify
#print axioms open_gate_iff_four
#print axioms one_overlap_iff_exact
end APFOne.TieOrbit
