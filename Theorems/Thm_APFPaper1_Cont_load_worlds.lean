/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper1_Cont_load_worlds
title: Two supplied worlds of the eight declared forms, with a monotone calibration and the identity continuation, in which prefix restriction fails, and in which it holds while contiguous-subword heredity fails
inputs_revision: 2026-11-14.1 (the eight declared forms as encoded, with B02 also in the builder seat's
 proposed form Def_APF_B02_DeclaredInput_r2_proposed, which is not a live node)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28:1224-1234 (C1 identity, C3 prefix restriction, stated as closure laws of
 Cont), 1240 ("the combined load is the load of the concatenation, not the sum of the two loads"),
 2197-2214 (resource preorder; a calibration is a monotone valuation with value 0 at 0), 3301 (W-her:
 natural for fragment-monotone budgets, "falsifiable in principle by nonseparable load models, and
 therefore hypothesized, not derived"). Author ruling of 2026-11-12: whole-word budget.
 Def_APFPaper1_ContinuationWords, Thm_APFPaper1_Cont_prefix_restriction, Def_APFPaper1_ContextualEquivalence
 and Reference/Ref_APFPaper1_Cont_prefix_countermodel (seat 01WrrBvu; that model has one raw state and a
 calibration that is not monotone, so it is not a world of the eight). Thm_APFB06_bridge_independence_eight
 (the pattern of this world). Codebank: nothing on prefix restriction or load monotonicity of words.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
the worlds (APFPaper1.LoadWorld, one for each of two load functions): one context; two raw states; two
 kinds of fragment, each running from the state `true` to itself and from nowhere else; the continuation
 class is the whole-word class Cont. Loads are natural numbers in their usual order, the calibration is the
 inclusion into the nonnegative reals, capacity 2, floor 1. The one protocol is the word of two fragments
 of the first kind, which bills 1. One distinction, the identity on the two states.
 Spike load (`false`): the empty word loads 0, a one-fragment word 3, every longer word 1.
 Warm-up load (`true`): the empty word loads 0, a word beginning with a fragment of the second kind 3,
 every other word 1.
statement: in both worlds (eight_hold) all eight declared forms hold; (meets_B02_r2) so does B02 with the
 sentence of revision 2026-11-14.1; (identity_holds) the empty word is a continuation from every state;
 (calibration_monotone, calibration_zero) the calibration is monotone and is 0 at 0.
 Spike world: (spike_prefix_restriction_fails) C3 fails; (spike_resource_not_monotone) an initial segment
 loads more than the whole word; (spike_not_prefixMonotone, spike_whole_ne_hereditary,
 spike_subword_heredity_fails) the consequences.
 Warm-up world: (warm_prefixMonotone, warm_prefix_restriction_holds) loads are prefix-monotone and C3
 holds; (warm_subword_heredity_fails) W-her fails: a final segment of a continuation is over budget alone.
reading: C3 does not follow from the eight declared forms with the whole-word budget, even with the
 Supplement's monotone calibration and with C1. What is missing is that an initial segment never loads more
 than the whole. W-her does not follow either, and it is strictly stronger than C3.
not_claimed: independence from the physical inputs as the author means them; that either load is physical;
 that C3 or W-her is false of the physical continuation class; anything about C2 or C4.
-/
import Definitions.Def_APFPaper5_Worlds_TwoObjects
import Definitions.Def_APFB06_ExtensionalJoint
import Definitions.Def_APFPaper1_ContextualEquivalence
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Theorems.Thm_APFPaper1_Cont_prefix_restriction
import Theorems.Thm_APFPaper1_Cont_subword_gives_prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper1.LoadWorld

abbrev Frag : Unit → Unit → Type := fun _ _ => Bool
abbrev Raw : Unit → Type := fun _ => Bool
abbrev Res : Unit → Type := fun _ => ℕ
abbrev Dist : Type := APFPaper5.Worlds.Dist

/-- Every fragment runs from the state `true` to the state `true`, and from nowhere else. -/
def step : (g h : Unit) → Frag g h → Raw g → Raw h → Prop := fun _ _ _ x y => x = true ∧ y = true

/-- The fragments of a word, in execution order. -/
def labels : {g h : Unit} → Word Frag g h → List Bool
  | _, _, Word.nil _ => []
  | _, _, Word.cons f w => f :: labels w

/-- The two loads. `false` is the spike load: a one-fragment word loads 3, a longer one 1. `true` is the
warm-up load: a word beginning with a fragment of the second kind loads 3, any other nonempty word 1. -/
def load : Bool → List Bool → ℕ
  | false, [] => 0
  | false, [_] => 3
  | false, _ :: _ :: _ => 1
  | true, [] => 0
  | true, false :: _ => 3
  | true, true :: _ => 1

theorem load_nil (m : Bool) : load m [] = 0 := by cases m <;> rfl
theorem load_two (m : Bool) : load m [true, true] = 1 := by cases m <;> rfl

def resource (m : Bool) : (g : Unit) → WordFrom Frag g → Res g := fun _ w => load m (labels w.2)
def calibration : (g : Unit) → Res g → NNReal := fun _ n => ((n : ℕ) : NNReal)
def C : Unit → NNReal := fun _ => 2

abbrev K (m : Bool) : (g : Unit) → Raw g → WordFrom Frag g → Prop :=
  Cont step (resource m) calibration C

/-- The word of one fragment of the first kind. -/
def w1 (g : Unit) : WordFrom Frag g := ⟨g, Word.cons (g := g) (h := g) (k := g) true (Word.nil g)⟩

/-- The word of two fragments of the first kind. -/
def w2 (g : Unit) : WordFrom Frag g :=
  ⟨g, Word.cons (g := g) (h := g) (k := g) true
    (Word.cons (g := g) (h := g) (k := g) true (Word.nil g))⟩

theorem runs_from_true : {g h : Unit} → (w : Word Frag g h) → Executes step w true true
  | _, _, Word.nil _ => rfl
  | _, _, Word.cons _ w => ⟨true, ⟨rfl, rfl⟩, runs_from_true w⟩

theorem no_run_from_false {g h k : Unit} (f : Frag g h) (w : Word Frag h k) (y : Raw k) :
    ¬ Executes step (Word.cons f w) false y := by
  rintro ⟨_, ⟨hx, _⟩, _⟩
  exact Bool.noConfusion hx

theorem bill_w2 (m : Bool) : calibration () (resource m () (w2 ())) = 1 := by
  show ((load m [true, true] : ℕ) : NNReal) = 1
  rw [load_two]
  exact Nat.cast_one

theorem w2_in (m : Bool) : K m () true (w2 ()) :=
  ⟨⟨true, runs_from_true _⟩, by rw [bill_w2]; exact one_le_two⟩

theorem profile_ne (m : Bool) : K m () true ≠ K m () false := by
  intro h
  have h2 : K m () false (w2 ()) := Eq.mp (congrFun h (w2 ())) (w2_in m)
  obtain ⟨⟨y, hy⟩, _⟩ := h2
  exact no_run_from_false _ _ y hy

theorem profile_inj (m : Bool) (a b : Bool) (h : K m () a = K m () b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h.symm (profile_ne m)
  · exact absurd h (profile_ne m)
  · rfl

/-- The mark as a distinction on the B01 quotient. -/
def markD (m : Bool) : APFB01.PhysicalState (K m ()) → Bool :=
  Quot.lift (fun x : Bool => x) (profile_inj m)

def D (m : Bool) : (g : Unit) → Set (APFB01.PhysicalState (K m g) → Bool) := fun _ => Set.univ

def markTask (m : Bool) : APFB06.Task (K m ()) (D m ()) := ⟨markD m, Set.mem_univ _⟩

def align (m : Bool) : APFB06.OriginalAlignment (K m ()) (D m ()) where
  carrier := APFB01.physicalClass (K m ()) true
  carried := {markTask m}
  active := by
    intro d hd
    rw [Finset.mem_singleton] at hd
    subst hd
    rfl

/-- The protocols: the two-fragment word. -/
def protocols : (g : Unit) → Set (WordFrom Frag g) := fun g => {w2 g}

def proto0 : {p // p ∈ protocols ()} := ⟨w2 (), rfl⟩

def maint (g : Unit) (_ : {p // p ∈ protocols g}) : Set Unit := Set.univ

def suffT (m : Bool) (g : Unit) (_ : {p // p ∈ protocols g}) (_ : Set Unit)
    (_ : APFB06.Task (K m g) (D m g)) : Prop := True
def usesT (m : Bool) (g : Unit) (_ : {p // p ∈ protocols g}) (_ : APFB06.Task (K m g) (D m g))
    (_ : Set Unit) : Prop := True

/-- The joint class: the extensional one on that record data. -/
def J (m : Bool) : (g : Unit) → Finset (APFB06.Task (K m g) (D m g)) → Set {p // p ∈ protocols g} :=
  fun g => APFB06.extensionalJoint (maint g) (suffT m g) (usesT m g)

theorem serves_all (m : Bool) (g : Unit) (p : {p // p ∈ protocols g})
    (S : Finset (APFB06.Task (K m g) (D m g))) : p ∈ J m g S :=
  fun _ _ => ⟨Set.univ, fun r _ => Set.mem_univ r, trivial, trivial⟩

def actualJoint (m : Bool) : Set (Sigma fun g => APFB06.OriginalAlignment (K m g) (D m g)) :=
  {⟨(), align m⟩}

def wholeRes (m : Bool) (g : Unit) (p : {p // p ∈ protocols g}) : Res g := resource m g p.val
def suff (g : Unit) (_ : {p // p ∈ protocols g}) (_ : Set Unit) (_ : Dist) : Prop := True
def uses (g : Unit) (_ : {p // p ∈ protocols g}) (_ : Dist) (_ : Set Unit) : Prop := True

/-- The eight declared forms on the supplied data. -/
def EightHold (m : Bool) : Prop :=
  APF_B01_DeclaredInput (K m ())
      (fun (f : APFB01.PhysicalState (K m ()) → Prop) (x : Bool) => f (APFB01.physicalClass (K m ()) x))
      (fun (f : APFB01.PhysicalState (K m ()) → Prop) (x : Bool) => f (APFB01.physicalClass (K m ()) x))
      (fun (f : APFB01.PhysicalState (K m ()) → Prop) (x : Bool) => f (APFB01.physicalClass (K m ()) x))
      (fun (f : APFB01.PhysicalState (K m ()) → Prop) (x : Bool) => f (APFB01.physicalClass (K m ()) x)) ∧
    APFB02.B02SourceMeaning (Context := Unit) (X := fun _ => Bool) (Q := fun g => WordFrom Frag g)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g}) (Record := fun _ => Unit)
      (K m) (fun _ d => d = id) maint suff uses ∧
    APFB03.B03TaskCost (Context := Unit) (D := fun _ => Dist)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g})
      (R := fun _ => ℕ) (Record := fun _ => Unit) (wholeRes m) calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Unit) (fun _ => (2 : ℝ)) ∧
    APFB05.MarginalFloor (Context := Unit) (D := fun _ => Dist)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g})
      (R := fun _ => ℕ) (Record := fun _ => Unit) (wholeRes m) calibration maint suff uses
      (fun _ _ => True) (fun _ => 2) (fun _ => 1) ∧
    APFB06.AmendedB06_20260914 (K m) (D m) protocols (J m) (fun g p => resource m g p.val) calibration C
      (actualJoint m) ∧
    APFB07a.A2Selection (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K m ()))
      (fun _ s => s = APFB01.physicalClass (K m ()) true) (fun _ _ => (1 : ℝ))
      (fun _ => APFB01.physicalClass (K m ()) true) ∧
    APFB07b.BWUniqueMinimum (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K m ()))
      (fun _ s => s = APFB01.physicalClass (K m ()) true) (fun _ _ => (1 : ℝ))

theorem bill_proto (m : Bool) (p : {p // p ∈ protocols ()}) :
    calibration () (wholeRes m () p) = 1 := by
  obtain ⟨q, hq⟩ := p
  have hq' : q = w2 () := hq
  subst hq'
  exact bill_w2 m

theorem cost_eq_one (m : Bool) (S : Finset Dist) :
    APFPaper1.Source.familyCost (wholeRes m ()) (calibration ()) (maint ()) (suff ()) (uses ()) S = 1 := by
  have hset : {c : ℝ | ∃ p : {p // p ∈ protocols ()},
      (∀ d ∈ S, ∃ sigma : Set Unit, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma) ∧
      ((calibration () (wholeRes m () p) : NNReal) : ℝ) = c} = ({1} : Set ℝ) := by
    ext c
    constructor
    · rintro ⟨p, _, h⟩
      rw [← h, bill_proto]
      exact NNReal.coe_one
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨proto0, fun d _ => ⟨Set.univ, fun r _ => Set.mem_univ r, trivial, trivial⟩,
        by rw [h, bill_proto]; exact NNReal.coe_one⟩
  have e : APFPaper1.Source.familyCost (wholeRes m ()) (calibration ()) (maint ()) (suff ()) (uses ()) S =
      sInf ({1} : Set ℝ) := congrArg sInf hset
  rw [e, csInf_singleton]

/-- All eight declared forms hold on the supplied data, for either load. -/
theorem eight_hold (m : Bool) : EightHold m := by
  have hdesc : ∀ f : APFB01.PhysicalState (K m ()) → Prop,
      APFB01.Descends (K m ()) (fun x : Bool => f (APFB01.physicalClass (K m ()) x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨?_, ?_, proto0, fun _ => True, fun _ _ => trivial, trivial, trivial⟩
    · intro x y h
      show d x = d y
      rw [profile_inj m x y h]
    · refine ⟨true, false, ?_⟩
      show d true ≠ d false
      rw [hd]
      decide
  · rintro ⟨⟩ d
    show 0 < APFPaper1.Source.familyCost (wholeRes m ()) (calibration ()) (maint ()) (suff ()) (uses ()) {d}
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
    show ((calibration () (wholeRes m () proto0) : NNReal) : ℝ) ≤ 1 + eta
    rw [bill_proto, NNReal.coe_one]
    linarith
  · have hb : calibration () (resource m () (w2 ())) ≤ 2 := by rw [bill_w2]; exact one_le_two
    refine ⟨⟨(), align m⟩, Set.mem_singleton _, Finset.singleton_nonempty _, ?_, proto0,
      serves_all _ _ _ _, true, ⟨true, runs_from_true _⟩, hb⟩
    refine le_trans (sInf_le ⟨proto0, serves_all _ _ _ _, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr hb
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K m ()) true, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-! ### B02 with the sentence of revision 2026-11-14.1 -/

theorem every_combination_held :
    APFB02.EveryCombinationHeld (fun (d : {f : Bool → Bool // f = id}) (x : Bool) => d.val x) := by
  intro S v
  refine ⟨v ⟨id, rfl⟩, fun e _ => ?_⟩
  obtain ⟨f, hf⟩ := e
  subst hf
  rfl

/-- The proposed declared form of B02 at revision 2026-11-14.1 holds in both worlds. -/
theorem meets_B02_r2 (m : Bool) :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Bool) (Q := fun g => WordFrom Frag g)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g}) (Record := fun _ => Unit)
      (K m) (fun _ d => d = id) maint suff uses :=
  ⟨(eight_hold m).2.1, fun _ => every_combination_held⟩

/-! ### What both worlds keep of the Supplement's vocabulary -/

/-- C1: the empty word is a continuation from every state. -/
theorem identity_holds (m : Bool) (x : Bool) : K m () x (nullWord ()) := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  show ((load m [] : ℕ) : NNReal) ≤ 2
  rw [load_nil, Nat.cast_zero]
  exact zero_le

/-- The calibration is monotone in the order of loads (Supplement 2209-2213). -/
theorem calibration_monotone (g : Unit) (a b : ℕ) (h : a ≤ b) : calibration g a ≤ calibration g b :=
  Nat.cast_le.mpr h

theorem calibration_zero (g : Unit) : calibration g 0 = 0 := Nat.cast_zero

/-- A word is admissible when it is a continuation from some state. -/
def Adm (m : Bool) : (g h : Unit) → Word Frag g h → Prop :=
  fun g h M => ∃ x : Raw g, K m g x ⟨h, M⟩

/-! ### The spike world: prefix restriction fails -/

theorem w1_prefix_w2 : IsPrefix (w1 ()) (w2 ()) :=
  ⟨Word.cons (g := ()) (h := ()) (k := ()) true (Word.nil ()), rfl⟩

/-- The one-fragment word is over budget, from every state. -/
theorem spike_w1_out (x : Bool) : ¬ K false () x (w1 ()) := by
  rintro ⟨_, hb⟩
  have hb' : ((3 : ℕ) : NNReal) ≤ 2 := hb
  norm_num at hb'

/-- C3 fails: the two-fragment word is a continuation from `true` and its one-fragment initial segment is
not. -/
theorem spike_prefix_restriction_fails :
    ¬ ∀ (g : Unit) (x : Raw g) (v w : WordFrom Frag g), IsPrefix v w → K false g x w → K false g x v :=
  fun h => spike_w1_out true (h () true (w1 ()) (w2 ()) w1_prefix_w2 (w2_in false))

/-- The exact failure: an initial segment carries more load than the whole word. -/
theorem spike_resource_not_monotone :
    ¬ ∀ (g : Unit) (v w : WordFrom Frag g), IsPrefix v w → resource false g v ≤ resource false g w := by
  intro h
  have h31 : (3 : ℕ) ≤ 1 := h () (w1 ()) (w2 ()) w1_prefix_w2
  exact absurd h31 (by decide)

theorem spike_not_prefixMonotone : ¬ PrefixMonotone (resource false) calibration := fun h =>
  spike_prefix_restriction_fails
    (fun g x v w hpre hw => cont_prefix step (resource false) calibration C h g x v w hpre hw)

/-- The whole-word class and the hereditary class differ. -/
theorem spike_whole_ne_hereditary :
    ¬ ∀ (g : Unit) (x : Raw g) (w : WordFrom Frag g),
      K false g x w ↔ ContHereditary step (resource false) calibration C g x w := fun h =>
  spike_prefix_restriction_fails
    ((prefix_closed_iff_hereditary step (resource false) calibration C).mpr h)

/-- W-her fails too, since it would give C3. -/
theorem spike_subword_heredity_fails : ¬ SubwordHeredity (K false) (Adm false) := fun h =>
  spike_prefix_restriction_fails
    (fun g x v w hpre hw =>
      prefix_closed_of_subwordHeredity step (resource false) calibration C h g x v w hpre hw)

/-! ### The warm-up world: prefix restriction holds, subword heredity fails -/

theorem labels_append : {g h k : Unit} → (w : Word Frag g h) → (u : Word Frag h k) →
    labels (w.append u) = labels w ++ labels u
  | _, _, _, Word.nil _, _ => rfl
  | _, _, _, Word.cons f w, u => by
      show f :: labels (w.append u) = f :: (labels w ++ labels u)
      rw [labels_append w u]

theorem load_warm_prefix (l l' : List Bool) : load true l ≤ load true (l ++ l') := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons b t => cases b <;> exact Nat.le_refl _

/-- In the warm-up world an initial segment never bills more than the whole word. -/
theorem warm_prefixMonotone : PrefixMonotone (resource true) calibration := by
  intro g v w hpre
  obtain ⟨u, hu⟩ := hpre
  apply calibration_monotone
  show load true (labels v.2) ≤ load true (labels w.2)
  rw [hu, labels_append]
  exact load_warm_prefix _ _

/-- C3 holds in the warm-up world. -/
theorem warm_prefix_restriction_holds (g : Unit) (x : Raw g) (v w : WordFrom Frag g)
    (hpre : IsPrefix v w) (hw : K true g x w) : K true g x v :=
  cont_prefix step (resource true) calibration C warm_prefixMonotone g x v w hpre hw

/-- W-her fails in the warm-up world: the word "first kind, then second kind" is a continuation from
`true`, and its final segment, the second kind alone, is over budget from every state. -/
theorem warm_subword_heredity_fails : ¬ SubwordHeredity (K true) (Adm true) := by
  intro h
  have hdef : K true () true
      (sandwich (Word.cons (g := ()) (h := ()) (k := ()) true (Word.nil ()))
        (Word.cons (g := ()) (h := ()) (k := ()) false (Word.nil ())) (Word.nil ())) := by
    refine ⟨⟨true, runs_from_true _⟩, ?_⟩
    show ((1 : ℕ) : NNReal) ≤ 2
    norm_num
  obtain ⟨x, _, hb⟩ := h () () () () _ _ _ true hdef
  have hb' : ((3 : ℕ) : NNReal) ≤ 2 := hb
  norm_num at hb'

end APFPaper1.LoadWorld

#print axioms APFPaper1.LoadWorld.eight_hold
#print axioms APFPaper1.LoadWorld.meets_B02_r2
#print axioms APFPaper1.LoadWorld.identity_holds
#print axioms APFPaper1.LoadWorld.spike_prefix_restriction_fails
#print axioms APFPaper1.LoadWorld.spike_resource_not_monotone
#print axioms APFPaper1.LoadWorld.spike_subword_heredity_fails
#print axioms APFPaper1.LoadWorld.warm_prefixMonotone
#print axioms APFPaper1.LoadWorld.warm_prefix_restriction_holds
#print axioms APFPaper1.LoadWorld.warm_subword_heredity_fails
