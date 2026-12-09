/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-13; not
 gated, not reviewed, not released, not built on the build box)
name: APFB06_held_relation_worlds
title: The eight declared forms hold in one supplied world where no relation is held and in another where the occupant holds one
inputs_revision: 2026-10-04.1 for the eight declared forms as encoded. Revised 2026-11-14 (v2) so that the
 second world also meets the sentence added to B02 at revision 2026-11-14.1: see Thm_APFB06_worlds_meet_B02_r2.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the eight declared-input definition nodes, unchanged. Def_APFB06_HeldRelation; Def_APFB06_
 AlignmentHoldsRelation; Thm_APFB06_held_relation_of_occupancy; Thm_APFB06_bridge_independence_eight and
 Thm_APFB06_held_family_world (the first world). The second world follows the pattern of
 Def_APFPaper5_Worlds_TwoObjects with three raw states, two distinctions, two protocols and two records.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
first world (APFB06.BridgeWorld): the world of the bridge-independence theorem. It has one distinction, so
 no task lies outside a nonempty family. (no_held_relation) HeldRelationExists fails. (not_hrel) not every
 actual joint alignment holds a relation.
second world (APFB06.RelationWorld): raw states a, b, c, e with four different continuation relations. Two
 distinctions: dA, true at a and e; dR, true at a and b. (v1 had no state e, so no state held dA without
 dR; v2 adds it and changes nothing else.) Two protocols: the light one bills 1 and keeps the
 record for dA; the full one bills 2 and keeps both records. Capacity 2, floor 1. The alignment sits at a
 and carries both distinctions. (eight_hold) all eight declared forms hold, B06 in the instantiation of the
 held-family theorems. (alignment_holds_relation) the alignment holds a relation: dR is tested and
 support-novel over the family of dA. (held_relation_exists, relation_pays) the theorems of
 Thm_APFB06_held_relation_of_occupancy apply and give HeldRelationExists and a third charge of at least the
 floor.
reading: the eight declared forms, as encoded and with B06 read under the joint-class ruling, neither give
 nor exclude a held relation. That an actual joint alignment holds one is independent of them.
not_claimed: independence from the physical inputs as the author means them; that either world is a
 physical context; that dR is "the relation between" anything.
-/
import Theorems.Thm_APFB06_held_relation_of_occupancy
import Theorems.Thm_APFB06_held_family_world
import Definitions.Def_APF_B04_DeclaredInput
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Source

/-! ### First world: no relation is held -/

namespace APFB06.BridgeWorld

instance instDecEqDomain (g : Unit) : DecidableEq {d : Raw g → Bool // Delta g d} :=
  fun a b => isTrue (Subtype.ext (a.2.trans b.2.symm))

/-- In the bridge world no nonempty family has a task outside it, so there is no held relation. -/
theorem no_held_relation :
    ¬ APFB06.HeldRelationExists (D := fun g => {d : Raw g → Bool // Delta g d})
      wholeRes calibration maint suff uses (fun _ _ => True) (fun g => ((C g : NNReal) : ℝ)) := by
  rintro ⟨g, S, r, ⟨d, hd⟩, hr, _⟩
  have h : r = d := Subtype.ext (r.property.trans d.property.symm)
  exact hr (h ▸ hd)

/-- So, B06 holding there, not every actual joint alignment holds a relation. -/
theorem not_hrel :
    ¬ (∀ o : Sigma fun g => APFB06.OriginalAlignment (K g)
          (APFB06.physicalDomain (K g) (Delta g) (hresp g)),
        o ∈ actualJointP →
        APFB06.AlignmentHoldsRelation (K o.1) (Delta o.1) (hresp o.1) (wholeRes o.1)
          (calibration o.1) (maint o.1) (suff o.1) (uses o.1) (fun _ => True) o.2) :=
  fun h => no_held_relation
    (APFB06.heldRelationExists_of_alignments_hold_relation K Delta hresp protocols maint suff uses
      wholeRes calibration C (fun _ _ => True) actualJointP world_B06_on_domain h)

end APFB06.BridgeWorld

/-! ### Second world: the occupant holds a relation -/

namespace APFB06.RelationWorld

inductive St
  | a | b | c | e
  deriving DecidableEq

/-- The continuation relation. The processes are the two protocols: `false` the light one, `true` the
full one. State a admits both, state b the full one only, state c neither, state e the light one only. -/
def cont : St → Bool → Prop
  | .a, _ => True
  | .b, q => q = true
  | .c, _ => False
  | .e, q => q = false

theorem cont_inj (x y : St) (h : cont x = cont y) : x = y := by
  have hab : cont St.a ≠ cont St.b := fun h =>
    Bool.noConfusion (show false = true from Eq.mp (congrFun h false) trivial)
  have hac : cont St.a ≠ cont St.c := fun h =>
    show False from Eq.mp (congrFun h false) trivial
  have hae : cont St.a ≠ cont St.e := fun h =>
    Bool.noConfusion (show true = false from Eq.mp (congrFun h true) trivial)
  have hbc : cont St.b ≠ cont St.c := fun h =>
    show False from Eq.mp (congrFun h true) rfl
  have hbe : cont St.b ≠ cont St.e := fun h =>
    Bool.noConfusion (show true = false from Eq.mp (congrFun h true) rfl)
  have hce : cont St.c ≠ cont St.e := fun h =>
    show False from Eq.mpr (congrFun h false) rfl
  cases x <;> cases y
  · rfl
  · exact absurd h hab
  · exact absurd h hac
  · exact absurd h hae
  · exact absurd h.symm hab
  · rfl
  · exact absurd h hbc
  · exact absurd h hbe
  · exact absurd h.symm hac
  · exact absurd h.symm hbc
  · rfl
  · exact absurd h hce
  · exact absurd h.symm hae
  · exact absurd h.symm hbe
  · exact absurd h.symm hce
  · rfl

abbrev K : (g : Unit) → St → Bool → Prop := fun _ => cont

/-- True at a and e. -/
def dA : St → Bool
  | .a => true
  | .e => true
  | _ => false

/-- True at a and b. -/
def dR : St → Bool
  | .a => true
  | .b => true
  | _ => false

/-- The distinction domain: dA and dR. -/
abbrev Delta : (g : Unit) → (St → Bool) → Prop := fun _ d => d = dA ∨ d = dR

noncomputable instance instDecEqDomain (g : Unit) : DecidableEq {d : St → Bool // Delta g d} :=
  Classical.decEq _

abbrev Dist : Type := {d : St → Bool // Delta () d}

theorem hresp (g : Unit) (d : {d : St → Bool // Delta g d}) (x y : St) (h : K g x = K g y) :
    d.val x = d.val y := by
  rw [cont_inj x y h]

def dAd : Dist := ⟨dA, Or.inl rfl⟩
def dRd : Dist := ⟨dR, Or.inr rfl⟩

theorem dRd_ne_dAd : dRd ≠ dAd := fun h =>
  Bool.noConfusion (show true = false from congrArg (fun d : Dist => d.val St.b) h)

/-- The protocols: both processes. -/
def protocols : (g : Unit) → Set Bool := fun _ => Set.univ

def pL : {p : Bool // p ∈ protocols ()} := ⟨false, Set.mem_univ _⟩
def pF : {p : Bool // p ∈ protocols ()} := ⟨true, Set.mem_univ _⟩

/-- Records: `false` is the record for dA, `true` the record for dR. A distinction's record is its value
at b. The light protocol keeps the first; the full protocol keeps both. -/
def maint (g : Unit) (p : {p : Bool // p ∈ protocols g}) : Set Bool := {r | r = false ∨ p.val = true}
def suff (g : Unit) (_ : {p : Bool // p ∈ protocols g}) (s : Set Bool)
    (d : {d : St → Bool // Delta g d}) : Prop := d.val St.b ∈ s
def uses (g : Unit) (_ : {p : Bool // p ∈ protocols g}) (d : {d : St → Bool // Delta g d})
    (s : Set Bool) : Prop := d.val St.b ∈ s
def wholeRes (g : Unit) (p : {p : Bool // p ∈ protocols g}) : Bool := p.val
def calibration (_ : Unit) : Bool → NNReal
  | true => 2
  | false => 1
def C : Unit → NNReal := fun _ => 2

theorem serves_iff (p : {p : Bool // p ∈ protocols ()}) (d : Dist) :
    (∃ sigma : Set Bool, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma) ↔
      (d.val St.b = false ∨ p.val = true) :=
  ⟨fun ⟨_, hs, hd, _⟩ => hs hd, fun h => ⟨maint () p, fun _ hr => hr, h, h⟩⟩

abbrev ServesFam (p : {p : Bool // p ∈ protocols ()}) (S : Finset Dist) : Prop :=
  ∀ d ∈ S, ∃ sigma : Set Bool, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma

theorem servesAll (S : Finset Dist) : ServesFam pF S :=
  fun d _ => (serves_iff pF d).mpr (Or.inr rfl)

noncomputable abbrev cost (S : Finset Dist) : ℝ :=
  familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S

abbrev billSet (S : Finset Dist) : Set ℝ :=
  {c : ℝ | ∃ p : {p : Bool // p ∈ protocols ()},
    ServesFam p S ∧ ((calibration () (wholeRes () p) : NNReal) : ℝ) = c}

theorem cost_eq (S : Finset Dist) : cost S = sInf (billSet S) := rfl

theorem bill_pL : ((calibration () (wholeRes () pL) : NNReal) : ℝ) = 1 := by
  show ((1 : NNReal) : ℝ) = 1
  exact NNReal.coe_one

theorem bill_pF : ((calibration () (wholeRes () pF) : NNReal) : ℝ) = 2 := by
  show ((2 : NNReal) : ℝ) = 2
  norm_num

theorem bill_of_full (p : {p : Bool // p ∈ protocols ()}) (h : p.val = true) :
    ((calibration () (wholeRes () p) : NNReal) : ℝ) = 2 := by
  obtain ⟨q, hq⟩ := p
  cases q
  · exact Bool.noConfusion h
  · exact bill_pF

theorem bill_ge_one (p : {p : Bool // p ∈ protocols ()}) :
    (1 : ℝ) ≤ ((calibration () (wholeRes () p) : NNReal) : ℝ) := by
  obtain ⟨q, hq⟩ := p
  cases q
  · exact le_of_eq bill_pL.symm
  · have h := bill_pF
    have h' : ((calibration () (wholeRes () (⟨true, hq⟩ : {p : Bool // p ∈ protocols ()})) : NNReal) : ℝ)
        = 2 := h
    rw [h']
    norm_num

theorem billSet_nonempty (S : Finset Dist) : (billSet S).Nonempty := ⟨_, pF, servesAll S, rfl⟩

theorem billSet_bdd (S : Finset Dist) : BddBelow (billSet S) :=
  ⟨0, by rintro c ⟨p, _, rfl⟩; exact NNReal.coe_nonneg _⟩

theorem one_le_cost (S : Finset Dist) : 1 ≤ cost S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty S) ?_
  rintro c ⟨p, _, rfl⟩
  exact bill_ge_one p

theorem cost_le_one (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = false) : cost S ≤ 1 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S)
    ⟨pL, fun d hd => (serves_iff pL d).mpr (Or.inl (h d hd)), bill_pL⟩

theorem cost_le_two (S : Finset Dist) : cost S ≤ 2 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pF, servesAll S, bill_pF⟩

theorem two_le_cost (S : Finset Dist) (h : ∃ d ∈ S, d.val St.b = true) : 2 ≤ cost S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty S) ?_
  rintro c ⟨p, hp, rfl⟩
  obtain ⟨d, hd, hdb⟩ := h
  rcases (serves_iff p d).mp (hp d hd) with h1 | h1
  · rw [hdb] at h1
    exact Bool.noConfusion h1
  · exact le_of_eq (bill_of_full p h1).symm

/-- The marginal floor of this world: a support-novel addition raises the cost by at least 1. -/
theorem floor_holds (S : Finset Dist) (d : Dist)
    (hnov : supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S d) :
    (1 : ℝ) ≤ cost (insert d S) - cost S := by
  obtain ⟨eta, heta, h⟩ := hnov
  by_cases hL : ∀ e ∈ S, e.val St.b = false
  · have hc1 : cost S ≤ 1 := cost_le_one S hL
    have h1 : 1 ≤ cost S := one_le_cost S
    have hwin : ((calibration () (wholeRes () pL) : NNReal) : ℝ) ≤ cost S + eta := by
      rw [bill_pL]
      linarith
    have hno := h pL (fun e he => (serves_iff pL e).mpr (Or.inl (hL e he))) hwin
    have hdb : d.val St.b = true := by
      apply eq_true_of_ne_false
      intro hf
      exact hno ⟨maint () pL, fun _ hr => hr, Or.inl hf⟩
    have h2 : 2 ≤ cost (insert d S) :=
      two_le_cost (insert d S) ⟨d, Finset.mem_insert_self d S, hdb⟩
    linarith
  · exfalso
    have hL' : ∃ e ∈ S, e.val St.b = true := by
      by_contra hne
      apply hL
      intro e he
      apply eq_false_of_ne_true
      intro ht
      exact hne ⟨e, he, ht⟩
    have h2 : 2 ≤ cost S := two_le_cost S hL'
    have hwin : ((calibration () (wholeRes () pF) : NNReal) : ℝ) ≤ cost S + eta := by
      rw [bill_pF]
      linarith
    exact h pF (servesAll S) hwin ⟨maint () pF, fun _ hr => hr, Or.inr rfl⟩

/-- The held family: both distinctions. -/
noncomputable def heldD : Finset Dist := {dAd, dRd}

/-- The occupant's alignment: it sits at a and carries dA and dR. -/
noncomputable def alignR : APFB06.OriginalAlignment (K ())
    (APFB06.physicalDomain (K ()) (Delta ()) (hresp ())) where
  carrier := APFB01.physicalClass (K ()) St.a
  carried := heldD.map (APFB06.taskEquiv (K ()) (Delta ()) (hresp ())).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · rfl
    · rw [Finset.mem_singleton.mp hd']
      rfl

theorem held_eq :
    APFB06.heldDistinctions (K ()) (Delta ()) (hresp ()) alignR = heldD := by
  ext d
  constructor
  · intro hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp ht
    show (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()))
      ((APFB06.taskEquiv (K ()) (Delta ()) (hresp ())).symm d') ∈ heldD
    rw [Equiv.apply_symm_apply]
    exact hd'
  · intro hd
    exact Finset.mem_map.mpr ⟨(APFB06.taskEquiv (K ()) (Delta ()) (hresp ())).symm d,
      Finset.mem_map.mpr ⟨d, hd, rfl⟩, Equiv.apply_symm_apply _ d⟩

def actualJointR : Set (Sigma fun g =>
    APFB06.OriginalAlignment (K g) (APFB06.physicalDomain (K g) (Delta g) (hresp g))) :=
  {⟨(), alignR⟩}

/-- B06 on this world in the instantiation of the held-family theorems. -/
theorem world_B06 :
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes calibration C actualJointR := by
  have hserve : ∀ S : Finset (APFB06.Task (K ())
      (APFB06.physicalDomain (K ()) (Delta ()) (hresp ()))),
      pF ∈ APFB06.extensionalJoint (maint ())
        (fun p s t => suff () p s (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t))
        (fun p t s => uses () p (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t) s) S :=
    fun _ _ _ => ⟨maint () pF, fun _ hr => hr, Or.inr rfl, Or.inr rfl⟩
  refine ⟨⟨(), alignR⟩, Set.mem_singleton _, ?_, ?_, pF, hserve _, St.a, trivial⟩
  · exact Finset.map_nonempty.mpr ⟨dAd, Finset.mem_insert_self _ _⟩
  · refine le_trans (sInf_le ⟨pF, hserve _, rfl⟩) ?_
    show ((2 : NNReal) : ENNReal) ≤ ((2 : NNReal) : ENNReal)
    exact le_refl _

/-- The eight declared forms on the supplied data, B06 in the instantiation of the held-family theorems. -/
def EightHold : Prop :=
  APF_B01_DeclaredInput (K ())
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x)) ∧
    APFB02.B02SourceMeaning (Context := Unit) (X := fun _ => St) (Q := fun _ => Bool)
      (P := fun g => {p : Bool // p ∈ protocols g}) (Record := fun _ => Bool)
      K Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Unit) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : Bool // p ∈ protocols g}) (R := fun _ => Bool) (Record := fun _ => Bool)
      wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Unit) (fun g => ((C g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Unit) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : Bool // p ∈ protocols g}) (R := fun _ => Bool) (Record := fun _ => Bool)
      wholeRes calibration maint suff uses (fun _ _ => True) (fun g => ((C g : NNReal) : ℝ))
      (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes calibration C actualJointR ∧
    APFB07a.A2Selection (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K ()))
      (fun _ s => s = APFB01.physicalClass (K ()) St.a) (fun _ _ => (1 : ℝ))
      (fun _ => APFB01.physicalClass (K ()) St.a) ∧
    APFB07b.BWUniqueMinimum (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K ()))
      (fun _ s => s = APFB01.physicalClass (K ()) St.a) (fun _ _ => (1 : ℝ))

/-- All eight declared forms hold on the supplied data. -/
theorem eight_hold : EightHold := by
  have hdesc : ∀ f : APFB01.PhysicalState (K ()) → Prop,
      APFB01.Descends (K ()) (fun x : St => f (APFB01.physicalClass (K ()) x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, world_B06, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨fun x y h => by rw [cont_inj x y h], ⟨St.a, St.c, ?_⟩, pF, Set.univ,
      fun _ _ => Or.inr rfl, Set.mem_univ _, Set.mem_univ _⟩
    rcases hd with rfl | rfl <;> decide
  · rintro ⟨⟩ d
    exact lt_of_lt_of_le one_pos (one_le_cost {d})
  · intro g
    show (0 : ℝ) ≤ ((2 : NNReal) : ℝ)
    exact NNReal.coe_nonneg _
  · rintro ⟨⟩
    exact ⟨one_pos, fun S d _ _ _ hnov => floor_holds S d hnov⟩
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K ()) St.a, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-- The occupant's alignment holds a relation: dR is tested and needs a record the family of dA does
not need. -/
theorem alignment_holds_relation :
    APFB06.AlignmentHoldsRelation (K ()) (Delta ()) (hresp ()) (wholeRes ()) (calibration ())
      (maint ()) (suff ()) (uses ()) (fun _ => True) alignR := by
  refine ⟨{dAd}, dRd, Finset.singleton_nonempty _, ?_, ?_, trivial, ?_⟩
  · exact fun h => dRd_ne_dAd (Finset.mem_singleton.mp h)
  · intro d hd
    rw [held_eq]
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    · rw [Finset.mem_singleton.mp h]
      exact Finset.mem_insert_self _ _
  · refine ⟨1 / 2, by norm_num, fun p _ hwin => ?_⟩
    rintro ⟨s, hs, hd⟩
    rcases hs hd with h1 | h1
    · exact Bool.noConfusion h1
    · have hc : cost {dAd} ≤ 1 :=
        cost_le_one {dAd} (fun e he => by rw [Finset.mem_singleton.mp he]; rfl)
      have hb := bill_of_full p h1
      have hwin' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ cost {dAd} + 1 / 2 := hwin
      rw [hb] at hwin'
      linarith

theorem alignments_hold_relation :
    ∀ o : Sigma fun g => APFB06.OriginalAlignment (K g)
        (APFB06.physicalDomain (K g) (Delta g) (hresp g)),
      o ∈ actualJointR →
      APFB06.AlignmentHoldsRelation (K o.1) (Delta o.1) (hresp o.1) (wholeRes o.1)
        (calibration o.1) (maint o.1) (suff o.1) (uses o.1) (fun _ => True) o.2 := by
  intro o ho
  have ho' : o = ⟨(), alignR⟩ := ho
  subst ho'
  exact alignment_holds_relation

/-- HeldRelationExists holds in this world, through the occupancy theorem. -/
theorem held_relation_exists :
    APFB06.HeldRelationExists (D := fun g => {d : St → Bool // Delta g d})
      wholeRes calibration maint suff uses (fun _ _ => True) (fun g => ((C g : NNReal) : ℝ)) :=
  APFB06.heldRelationExists_of_alignments_hold_relation K Delta hresp protocols maint suff uses
    wholeRes calibration C (fun _ _ => True) actualJointR world_B06 alignments_hold_relation

/-- And B05 prices it: inside the held family the relation costs at least the floor on top. -/
theorem relation_pays :
    ∃ (S : Finset Dist) (r : Dist), S.Nonempty ∧ r ∉ S ∧ cost S + 1 ≤ cost (insert r S) := by
  obtain ⟨o, ho, _, S, r, hne, hr, _, hcost⟩ := APFB06.held_relation_pays_floor K Delta hresp
    protocols maint suff uses wholeRes calibration C (fun _ _ => True) (fun _ => (1 : ℝ))
    actualJointR eight_hold.2.2.2.2.1 world_B06 alignments_hold_relation
  have ho' : o = ⟨(), alignR⟩ := ho
  subst ho'
  exact ⟨S, r, hne, hr, hcost⟩

end APFB06.RelationWorld

#print axioms APFB06.BridgeWorld.no_held_relation
#print axioms APFB06.BridgeWorld.not_hrel
#print axioms APFB06.RelationWorld.eight_hold
#print axioms APFB06.RelationWorld.alignment_holds_relation
#print axioms APFB06.RelationWorld.held_relation_exists
#print axioms APFB06.RelationWorld.relation_pays
