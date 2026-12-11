/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-13; not
 gated, not reviewed, not released, not built on the build box)
name: APFB06_bridge_independence_eight
title: The eight declared forms hold on a small supplied world in which the endpoint bridge fails
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the eight declared-input definition nodes, unchanged. The construction and the proof of the eight
 follow Def_APFPaper5_Worlds_TwoObjects and APFPaper5.Worlds.eight_hold_of_two_objects (session
 EthanBrooke-01WrrBvu), with processes taken to be continuation words so that execution and the Regulation
 vocabulary are available. Thm_APFB06_occupant_regulation (the bridge `hbridge`).
consumes_inputs: none as hypotheses. The eight declared forms are PROVED of supplied data. This certifies
 nothing about the physical inputs.
world: one context; raw states true and false; one fragment, which runs from true to false and from nowhere
 else; every word bills 1, capacity 2. The protocols are the one-fragment word. One record; one raw
 distinction (the identity); record data as in the two-object worlds. The mark reads the raw value. The
 alignment has carrier the class of true and carries the mark as a distinction on the B01 quotient. B06 is
 the instance on this data with that alignment as the actual joint alignment and with joint class the PROPOSED
 extensional one (Def_APFB06_ExtensionalJoint) on record data under which, as in the two-object worlds, every
 protocol serves every task. So the bridge fails at the extensional joint class too.
statement: (eight_hold) all eight declared forms hold on this data, B06 being the instance just described.
 (mark_bound, mark_is_carried, null_in_budget) the mark is the carried distinction, read on the quotient,
 and the empty word is within budget. (J_never_saves) every run of every protocol of the joint class ends
 where the mark reads false. (not_hbridge, not_some_run) the bridge of APFB06.occupant_jointly_held, and the
 weaker form asking only for some run, both fail. (jointly_holdable) the mark is nevertheless jointly
 holdable at the raw state true, by the empty response; (bridge_free_route_applies) the same through
 APFB06.occupant_jointly_held_of_binding. (refuted_statement_is_the_frozen_bridge) the statement refuted
 is the frozen theorem's `hbridge` at this data.
reading: the eight declared forms, as encoded, do not decide where a protocol of the joint class ends.
not_claimed: independence from the physical inputs as the author means them; anything about record data that
 carries a law (here `sufficient` is True throughout, as in the two-object worlds); that this world is a physical
 context; that the source's joint class may contain a protocol that destroys what the alignment carries.
-/
import Definitions.Def_APFPaper5_Worlds_TwoObjects
import Definitions.Def_APFPaper1_Regulation
import Definitions.Def_APFB06_ExtensionalJoint
import Theorems.Thm_APFB06_occupant_regulation
import Theorems.Thm_APFB06_alignment_marks_held
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFB06.BridgeWorld

abbrev Frag : Unit → Unit → Type := fun _ _ => Unit
abbrev Raw : Unit → Type := fun _ => Bool
abbrev Res : Unit → Type := fun _ => Unit
abbrev Dist : Type := APFPaper5.Worlds.Dist

def step : (g h : Unit) → Frag g h → Raw g → Raw h → Prop := fun _ _ _ x y => x = true ∧ y = false
def resource : (g : Unit) → WordFrom Frag g → Res g := fun _ _ => ()
def calibration : (g : Unit) → Res g → NNReal := fun _ _ => 1
def C : Unit → NNReal := fun _ => 2
def reads : (h : Unit) → Raw h → Unit → Bool := fun _ y _ => y

abbrev K : (g : Unit) → Raw g → WordFrom Frag g → Prop := Cont step resource calibration C

/-- The one-fragment word. -/
def one (g : Unit) : WordFrom Frag g := ⟨g, Word.cons (g := g) (h := g) (k := g) () (Word.nil g)⟩

theorem budget (g : Unit) (w : WordFrom Frag g) : calibration g (resource g w) ≤ C g :=
  show (1 : NNReal) ≤ 2 from one_le_two

theorem one_runs : Executes step (one ()).2 true false := ⟨false, ⟨rfl, rfl⟩, rfl⟩

theorem one_only_from_true_to_false (x : Raw ()) (y : Raw (one ()).1)
    (h : Executes step (one ()).2 x y) : x = true ∧ y = false := by
  obtain ⟨y', ⟨hx, hy'⟩, hnil⟩ := h
  have hyy : y' = y := hnil
  exact ⟨hx, hyy ▸ hy'⟩

theorem profile_ne : K () true ≠ K () false := by
  intro h
  have h1 : K () true (one ()) := ⟨⟨false, one_runs⟩, budget _ _⟩
  have h2 : K () false (one ()) := Eq.mp (congrFun h (one ())) h1
  obtain ⟨⟨y, hy⟩, _⟩ := h2
  exact Bool.noConfusion (one_only_from_true_to_false false y hy).1

theorem profile_inj (a b : Bool) (h : K () a = K () b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h.symm profile_ne
  · exact absurd h profile_ne
  · rfl

/-- The mark as a distinction on the B01 quotient. -/
def markD : APFB01.PhysicalState (K ()) → Bool := Quot.lift (fun x : Bool => x) profile_inj

def D : (g : Unit) → Set (APFB01.PhysicalState (K g) → Bool) := fun _ => Set.univ

def markTask : APFB06.Task (K ()) (D ()) := ⟨markD, Set.mem_univ _⟩

def align : APFB06.OriginalAlignment (K ()) (D ()) where
  carrier := APFB01.physicalClass (K ()) true
  carried := {markTask}
  active := by
    intro d hd
    rw [Finset.mem_singleton] at hd
    subst hd
    rfl

/-- The protocols: the one-fragment word. -/
def protocols : (g : Unit) → Set (WordFrom Frag g) := fun g => {one g}

def proto0 : {p // p ∈ protocols ()} := ⟨one (), rfl⟩

def maint (g : Unit) (_ : {p // p ∈ protocols g}) : Set Unit := Set.univ

/-- Record data for B06's tasks, as in the two-object worlds: no law, every protocol serves every task. -/
def suffT (g : Unit) (_ : {p // p ∈ protocols g}) (_ : Set Unit) (_ : APFB06.Task (K g) (D g)) : Prop :=
  True
def usesT (g : Unit) (_ : {p // p ∈ protocols g}) (_ : APFB06.Task (K g) (D g)) (_ : Set Unit) : Prop :=
  True

/-- The joint class: the PROPOSED extensional one (Def_APFB06_ExtensionalJoint) on that record data. -/
def J : (g : Unit) → Finset (APFB06.Task (K g) (D g)) → Set {p // p ∈ protocols g} :=
  fun g => APFB06.extensionalJoint (maint g) (suffT g) (usesT g)

theorem serves_all (g : Unit) (p : {p // p ∈ protocols g}) (S : Finset (APFB06.Task (K g) (D g))) :
    p ∈ J g S :=
  fun _ _ => ⟨Set.univ, fun r _ => Set.mem_univ r, trivial, trivial⟩

def actualJoint : Set (Sigma fun g => APFB06.OriginalAlignment (K g) (D g)) := {⟨(), align⟩}

def wholeRes (g : Unit) (p : {p // p ∈ protocols g}) : Res g := resource g p.val
def suff (g : Unit) (_ : {p // p ∈ protocols g}) (_ : Set Unit) (_ : Dist) : Prop := True
def uses (g : Unit) (_ : {p // p ∈ protocols g}) (_ : Dist) (_ : Set Unit) : Prop := True

/-- The eight declared forms on the supplied data; B06 is the instance with the alignment `align`. -/
def EightHold : Prop :=
  APF_B01_DeclaredInput (K ())
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : Bool) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : Bool) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : Bool) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : Bool) => f (APFB01.physicalClass (K ()) x)) ∧
    APFB02.B02SourceMeaning (Context := Unit) (X := fun _ => Bool) (Q := fun g => WordFrom Frag g)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g}) (Record := fun _ => Unit)
      K (fun _ d => d = id) maint suff uses ∧
    APFB03.B03TaskCost (Context := Unit) (D := fun _ => Dist)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g})
      (R := fun _ => Unit) (Record := fun _ => Unit) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Unit) (fun _ => (2 : ℝ)) ∧
    APFB05.MarginalFloor (Context := Unit) (D := fun _ => Dist)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g})
      (R := fun _ => Unit) (Record := fun _ => Unit) wholeRes calibration maint suff uses
      (fun _ _ => True) (fun _ => 2) (fun _ => 1) ∧
    APFB06.AmendedB06_20260914 K D protocols J (fun g p => resource g p.val) calibration C
      actualJoint ∧
    APFB07a.A2Selection (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K ()))
      (fun _ s => s = APFB01.physicalClass (K ()) true) (fun _ _ => (1 : ℝ))
      (fun _ => APFB01.physicalClass (K ()) true) ∧
    APFB07b.BWUniqueMinimum (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K ()))
      (fun _ s => s = APFB01.physicalClass (K ()) true) (fun _ _ => (1 : ℝ))

theorem cost_eq_one (S : Finset Dist) :
    APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S = 1 := by
  have hset : {c : ℝ | ∃ p : {p // p ∈ protocols ()},
      (∀ d ∈ S, ∃ sigma : Set Unit, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma) ∧
      ((calibration () (wholeRes () p) : NNReal) : ℝ) = c} = ({1} : Set ℝ) := by
    ext c
    constructor
    · rintro ⟨p, _, h⟩
      rw [← h]
      exact NNReal.coe_one
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨proto0, fun d _ => ⟨Set.univ, fun r _ => Set.mem_univ r, trivial, trivial⟩,
        by rw [h]; exact NNReal.coe_one⟩
  have e : APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S =
      sInf ({1} : Set ℝ) := congrArg sInf hset
  rw [e, csInf_singleton]

/-- All eight declared forms hold on the supplied data. -/
theorem eight_hold : EightHold := by
  have hdesc : ∀ f : APFB01.PhysicalState (K ()) → Prop,
      APFB01.Descends (K ()) (fun x : Bool => f (APFB01.physicalClass (K ()) x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨?_, ?_, proto0, fun _ => True, fun _ _ => trivial, trivial, trivial⟩
    · intro x y h
      show d x = d y
      rw [profile_inj x y h]
    · refine ⟨true, false, ?_⟩
      show d true ≠ d false
      rw [hd]
      decide
  · rintro ⟨⟩ d
    show 0 < APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) {d}
    rw [cost_eq_one]
    norm_num
  · intro g
    show (0 : ℝ) ≤ 2
    norm_num
  · rintro ⟨⟩
    refine ⟨by norm_num, fun S d _ _ _ hnov => ?_⟩
    exfalso
    obtain ⟨eta, heta, h⟩ := hnov
    refine h proto0 (fun e _ => ⟨Set.univ, fun r _ => Set.mem_univ r, trivial, trivial⟩) ?_
      ⟨Set.univ, fun r _ => Set.mem_univ r, trivial⟩
    rw [cost_eq_one]
    show ((1 : NNReal) : ℝ) ≤ 1 + eta
    rw [NNReal.coe_one]
    linarith
  · refine ⟨⟨(), align⟩, Set.mem_singleton _, Finset.singleton_nonempty _, ?_, proto0,
      serves_all _ _ _, true, ⟨false, one_runs⟩, budget _ _⟩
    refine le_trans (sInf_le ⟨proto0, serves_all _ _ _, rfl⟩) ?_
    show ((1 : NNReal) : ENNReal) ≤ ((2 : NNReal) : ENNReal)
    exact ENNReal.coe_le_coe.mpr one_le_two
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K ()) true, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-- B06 on this data, as the sixth of the eight. -/
theorem world_B06 :
    APFB06.AmendedB06_20260914 K D protocols J (fun g p => resource g p.val) calibration C
      actualJoint := eight_hold.2.2.2.2.2.1

/-- The statement refuted in `not_hbridge` is the hypothesis `hbridge` of the frozen theorem
`APFB06.occupant_jointly_held` at this data: supplied with it, that theorem applies. -/
theorem refuted_statement_is_the_frozen_bridge
    (h : ∀ o : Sigma fun g => APFB06.OriginalAlignment (K g) (D g), o ∈ actualJoint →
        ∀ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried →
        ∀ (x : Raw o.1) (y : Raw p.val.1), Executes step p.val.2 x y →
          reads p.val.1 y () = true ∧ reads p.val.1 y () = true) :
    ∃ (g : Unit) (x : Raw g),
      APFPaper1.Regulation.JointlyHoldable step resource calibration C reads g x () () :=
  APFB06.occupant_jointly_held step resource calibration C D protocols J actualJoint reads () ()
    world_B06 h

theorem mark_is_carried : markTask ∈ align.carried := Finset.mem_singleton_self _

theorem mark_bound :
    ∀ y : Raw (), reads () y () = markTask.val (APFB01.physicalClass (K ()) y) := fun _ => rfl

theorem null_in_budget : ∀ g : Unit, calibration g (resource g (nullWord g)) ≤ C g :=
  fun g => budget g _

/-- Every run of every protocol of the joint class ends where the mark reads false. -/
theorem J_never_saves (p : {p // p ∈ protocols ()}) (_ : p ∈ J () align.carried)
    (x : Raw ()) (y : Raw p.val.1) (hy : Executes step p.val.2 x y) : reads p.val.1 y () = false := by
  obtain ⟨pv, hpv⟩ := p
  have hpe : pv = one () := hpv
  subst hpe
  exact (one_only_from_true_to_false x y hy).2

/-- The endpoint bridge of `APFB06.occupant_jointly_held` fails. -/
theorem not_hbridge :
    ¬ (∀ o : Sigma fun g => APFB06.OriginalAlignment (K g) (D g), o ∈ actualJoint →
        ∀ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried →
        ∀ (x : Raw o.1) (y : Raw p.val.1), Executes step p.val.2 x y →
          reads p.val.1 y () = true ∧ reads p.val.1 y () = true) := by
  intro h
  have h1 : reads (one ()).1 false () = true :=
    (h ⟨(), align⟩ (Set.mem_singleton _) proto0 (serves_all _ _ _) true false one_runs).1
  exact Bool.noConfusion h1

/-- The weaker bridge (some run of an available protocol of the joint class) fails too. -/
theorem not_some_run :
    ¬ (∀ o : Sigma fun g => APFB06.OriginalAlignment (K g) (D g), o ∈ actualJoint →
        ∀ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried →
        ∀ x : Raw o.1, K o.1 x p.val →
          ∃ y : Raw p.val.1, Executes step p.val.2 x y ∧
            reads p.val.1 y () = true ∧ reads p.val.1 y () = true) := by
  intro h
  obtain ⟨y, hy, h1, _⟩ := h ⟨(), align⟩ (Set.mem_singleton _) proto0 (serves_all _ _ _) true
    ⟨⟨false, one_runs⟩, budget _ _⟩
  have h0 : reads (one ()).1 y () = false := (one_only_from_true_to_false true y hy).2
  rw [h0] at h1
  exact Bool.noConfusion h1

/-- The mark is nevertheless jointly holdable at the raw state true, by the empty response. -/
theorem jointly_holdable :
    APFPaper1.Regulation.JointlyHoldable step resource calibration C reads () true () () :=
  ⟨nullWord (), budget _ _, true, rfl, rfl, rfl⟩

/-- The bridge-free route applies in this world: B06, the empty word within budget, and the mark read as
a carried distinction give joint holdability through `APFB06.occupant_jointly_held_of_binding`. -/
theorem bridge_free_route_applies :
    ∃ (g : Unit) (x : Raw g),
      APFPaper1.Regulation.JointlyHoldable step resource calibration C reads g x () () :=
  APFB06.occupant_jointly_held_of_binding step resource calibration C D protocols J actualJoint reads
    () () world_B06 null_in_budget (fun o ho => by
      have ho' : o = ⟨(), align⟩ := ho
      subst ho'
      exact ⟨markTask, mark_is_carried, markTask, mark_is_carried, mark_bound, mark_bound⟩)

end APFB06.BridgeWorld

#print axioms APFB06.BridgeWorld.eight_hold
#print axioms APFB06.BridgeWorld.not_hbridge
#print axioms APFB06.BridgeWorld.not_some_run
#print axioms APFB06.BridgeWorld.J_never_saves
#print axioms APFB06.BridgeWorld.jointly_holdable
