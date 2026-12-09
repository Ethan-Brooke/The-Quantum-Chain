/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFB06_readings_world
title: One supplied world meets the eight declared forms, B02 with its second sentence, B06 at the extensional joint class, the held-relation reading, and the four record sentences adopted on 2026-11-14, all together
inputs_revision: 2026-11-14.1 (the eight declared forms as encoded, with B02 also in the builder seat's
 proposed form Def_APF_B02_DeclaredInput_r2_proposed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's rulings: joint class (2026-11-13 15:54 HST), held relation (2026-11-13 17:23 HST), B02's
 second sentence (2026-11-14, inputs revision 2026-11-14.1), and "Proceed as proposed" (2026-11-14 13:00
 HST), read in RULING_calls_2026-11-14 as adopting: no step erases a record; the bill of a word is the sum of
 the costs of the records it keeps; what a word keeps on its own it keeps when run after another fragment;
 for every family some admitted protocol keeps exactly the records the family needs. The author,
 2026-11-14 15:12 HST: "Build the world". Pattern: Thm_APFB06_held_relation_worlds (the relation world) and
 Thm_APFPaper1_Cont_load_worlds. Paper 1 Supplement v9.28 and the codebank were consulted for passes 8, 11
 and 12, on which this rests; nothing new was looked up for this pass, which adds no physical statement.
consumes_inputs: none as hypotheses. Declared forms and readings are PROVED of supplied data, which
 certifies nothing about the physical inputs.
the world (APFB06.ReadingsWorld): one context. Four raw states, one for each combination of sides of two
 distinctions dA and dR. Two records, ra and rr; each is also the one fragment that keeps it. A fragment
 runs where its distinction is held true, and a step leaves the state where it was. The continuation class
 is the whole-word class. A word keeps the records of its fragments; its bill is the number of records it
 keeps (each costs 1); capacity 2; floor 1. Every word is a protocol. dA needs ra, dR needs rr. The occupant
 sits where both are held true and carries both.
statement: (eight_hold) all eight declared forms hold, B06 at the extensional joint class on the physical
 domain; (meets_B02_r2) B02 holds with its second sentence; (alignments_hold_relation) every actual joint
 alignment holds a relation; (sum_holds, keep_holds, after_holds, capacity_holds, empty_keeps_nothing) the
 record sentences hold of every word; (available) every family has a protocol keeping exactly the records
 it needs. So, by the theorems of passes 8, 12 and 13: (cost_eq_card) family cost is the number of records
 needed; (cost_subadditive); (prefix_restriction_holds) C3; (identity_holds) C1; (subword_heredity_holds)
 W-her. (word_fixes_state) every executing word ends where it began.
reading: the adopted readings of this seat do not clash with one another or with the eight declared forms.
 The instance is not thin in the way the bridge world was: words here draw records, bills take the values
 0, 1 and 2, and the relation costs its own floor.
not_claimed: that the readings are true; that they follow from the declared forms (they do not: the spike,
 warm-up and residue worlds); that this world is a physical context. The builder seat's two hold
 readings are checked in Thm_APFB06_readings_world_holds; in this world every word fixes the state, which
 is the case where nothing moves. A2's protocol binding and the continuity clause are not checked here.
-/
import Definitions.Def_APFPaper5_Worlds_TwoObjects
import Definitions.Def_APFB06_ExtensionalJoint
import Definitions.Def_APFB06_AlignmentHoldsRelation
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Definitions.Def_APF_B04_DeclaredInput
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput
import Theorems.Thm_APFPaper1_familyCost_count
import Theorems.Thm_APFPaper1_Cont_prefix_from_sum_and_keep
import Theorems.Thm_APFPaper1_Cont_identity_from_sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFB06.ReadingsWorld

/-- The records. Each is also the fragment that keeps it. -/
inductive Rc
  | ra | rr
  deriving DecidableEq

abbrev Frag : Unit → Unit → Type := fun _ _ => Rc

/-- Raw states: the side of dA, then the side of dR. -/
abbrev St : Type := Bool × Bool

abbrev Raw : Unit → Type := fun _ => St
abbrev Res : Unit → Type := fun _ => Finset Rc

/-- Where a fragment can run: the record of a distinction is kept where the distinction is held true. -/
def runs : Rc → St → Prop
  | .ra, x => x.1 = true
  | .rr, x => x.2 = true

/-- A step runs its fragment and leaves the state where it was. -/
def step : (g h : Unit) → Frag g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = x

/-- The fragments of a word, in execution order. -/
def labels : {g h : Unit} → Word Frag g h → List Rc
  | _, _, Word.nil _ => []
  | _, _, Word.cons f w => f :: labels w

/-- What a word keeps: the records of its fragments. -/
def kept (g : Unit) (w : WordFrom Frag g) : Finset Rc := (labels w.2).toFinset

def resource : (g : Unit) → WordFrom Frag g → Res g := fun g w => kept g w
def calibration : (g : Unit) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)
def C : Unit → NNReal := fun _ => 2

/-- Each record costs 1. -/
def recCost : Rc → NNReal := fun _ => 1

abbrev K : (g : Unit) → Raw g → WordFrom Frag g → Prop := Cont step resource calibration C

/-! ### Execution -/

theorem executes_of_runs : {g h : Unit} → (w : Word Frag g h) → (x : St) →
    (∀ r ∈ labels w, runs r x) → Executes step w x x
  | _, _, Word.nil _, _, _ => rfl
  | _, _, Word.cons f w, x, h =>
      ⟨x, ⟨h f (List.mem_cons.mpr (Or.inl rfl)), rfl⟩,
        executes_of_runs w x (fun r hr => h r (List.mem_cons.mpr (Or.inr hr)))⟩

theorem runs_of_executes : {g h : Unit} → (w : Word Frag g h) → (x y : St) →
    Executes step w x y → ∀ r ∈ labels w, runs r x
  | _, _, Word.nil _, _, _, _ => fun r hr => by cases hr
  | _, _, Word.cons f w, x, y, h => by
      obtain ⟨y', ⟨hf, hy'⟩, hrest⟩ := h
      subst hy'
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hf
      · exact runs_of_executes w _ y hrest r hr'

/-- Every executing word ends in the state it began in. -/
theorem word_fixes_state : {g h : Unit} → (w : Word Frag g h) → (x y : St) →
    Executes step w x y → y = x
  | _, _, Word.nil _, _, _, h => h.symm
  | _, _, Word.cons _ w, x, y, h => by
      obtain ⟨y', ⟨_, hy'⟩, hrest⟩ := h
      subst hy'
      exact word_fixes_state w _ y hrest

/-! ### Words from lists of records -/

def wordOf : (g : Unit) → List Rc → Word Frag g g
  | g, [] => Word.nil g
  | g, r :: l => Word.cons (g := g) (h := g) (k := g) r (wordOf g l)

theorem labels_wordOf (g : Unit) (l : List Rc) : labels (wordOf g l) = l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
      show r :: labels (wordOf g l) = r :: l
      rw [ih]

/-- The word that keeps the listed records, in that order. -/
def wd (g : Unit) (l : List Rc) : WordFrom Frag g := ⟨g, wordOf g l⟩

theorem labels_wd (g : Unit) (l : List Rc) : labels (wd g l).2 = l := labels_wordOf g l

theorem kept_wd (g : Unit) (l : List Rc) : kept g (wd g l) = l.toFinset := by
  show (labels (wordOf g l)).toFinset = l.toFinset
  rw [labels_wordOf]

theorem mem_K_iff (x : St) (w : WordFrom Frag ()) :
    K () x w ↔ (∀ r ∈ labels w.2, runs r x) ∧ (kept () w).card ≤ 2 := by
  have h2 : ((2 : ℕ) : NNReal) = 2 := by norm_num
  constructor
  · rintro ⟨⟨y, hy⟩, hb⟩
    refine ⟨runs_of_executes w.2 x y hy, ?_⟩
    have hb' : (((kept () w).card : ℕ) : NNReal) ≤ ((2 : ℕ) : NNReal) := by
      rw [h2]
      exact hb
    exact Nat.cast_le.mp hb'
  · rintro ⟨hr, hc⟩
    refine ⟨⟨x, executes_of_runs w.2 x hr⟩, ?_⟩
    have h : (((kept () w).card : ℕ) : NNReal) ≤ ((2 : ℕ) : NNReal) := Nat.cast_le.mpr hc
    rw [h2] at h
    exact h

theorem wd_in_iff (x : St) (l : List Rc) :
    K () x (wd () l) ↔ (∀ r ∈ l, runs r x) ∧ l.toFinset.card ≤ 2 := by
  rw [mem_K_iff, labels_wd, kept_wd]

theorem wA_in_iff (x : St) : K () x (wd () [Rc.ra]) ↔ x.1 = true := by
  rw [wd_in_iff]
  constructor
  · intro h
    exact h.1 Rc.ra (List.mem_singleton.mpr rfl)
  · intro h
    exact ⟨fun r hr => by rw [List.mem_singleton.mp hr]; exact h, by decide⟩

theorem wR_in_iff (x : St) : K () x (wd () [Rc.rr]) ↔ x.2 = true := by
  rw [wd_in_iff]
  constructor
  · intro h
    exact h.1 Rc.rr (List.mem_singleton.mpr rfl)
  · intro h
    exact ⟨fun r hr => by rw [List.mem_singleton.mp hr]; exact h, by decide⟩

/-- Where both distinctions are held true, the word keeping both records is a continuation. -/
theorem wAR_in : K () (true, true) (wd () [Rc.ra, Rc.rr]) :=
  (wd_in_iff _ _).mpr ⟨fun r _ => by cases r <;> rfl, by decide⟩

/-- Different raw states have different continuation profiles. -/
theorem profile_inj (x y : St) (h : K () x = K () y) : x = y := by
  have h1 : x.1 = true ↔ y.1 = true := by
    rw [← wA_in_iff x, ← wA_in_iff y, h]
  have h2 : x.2 = true ↔ y.2 = true := by
    rw [← wR_in_iff x, ← wR_in_iff y, h]
  exact Prod.ext (Bool.eq_iff_iff.mpr h1) (Bool.eq_iff_iff.mpr h2)

/-! ### The distinctions and what they need -/

def dA : St → Bool := fun x => x.1
def dR : St → Bool := fun x => x.2

/-- The distinction domain: dA and dR. -/
abbrev Delta : (g : Unit) → (St → Bool) → Prop := fun _ d => d = dA ∨ d = dR

noncomputable instance instDecEqDomain (g : Unit) : DecidableEq {d : St → Bool // Delta g d} :=
  Classical.decEq _

abbrev Dist : Type := {d : St → Bool // Delta () d}

theorem hresp (g : Unit) (d : {d : St → Bool // Delta g d}) (x y : St) (h : K g x = K g y) :
    d.val x = d.val y := by
  cases g
  rw [profile_inj x y h]

def dAd : Dist := ⟨dA, Or.inl rfl⟩
def dRd : Dist := ⟨dR, Or.inr rfl⟩

theorem dRd_ne_dAd : dRd ≠ dAd := fun h =>
  Bool.noConfusion (show false = true from congrArg (fun d : Dist => d.val (true, false)) h)

/-- The record a distinction needs: ra for dA, rr for dR. Read off the state where dA is held true and dR
false. -/
def recOf (d : Dist) : Rc := cond (d.val (true, false)) Rc.ra Rc.rr

/-- The records a distinction needs. -/
def fam (d : Dist) : Finset Rc := {recOf d}

/-! ### Protocols: every word -/

def protocols : (g : Unit) → Set (WordFrom Frag g) := fun _ => Set.univ

abbrev Pr (g : Unit) : Type := {p : WordFrom Frag g // p ∈ protocols g}

def pOf (l : List Rc) : Pr () := ⟨wd () l, Set.mem_univ _⟩

/-- The protocol keeping both records. -/
def pAR : Pr () := pOf [Rc.ra, Rc.rr]

def keptP (p : Pr ()) : Finset Rc := kept () p.val

def maint (g : Unit) (p : {p : WordFrom Frag g // p ∈ protocols g}) : Set Rc := ↑(kept g p.val)
def suff (g : Unit) (_ : {p : WordFrom Frag g // p ∈ protocols g}) (s : Set Rc)
    (d : {d : St → Bool // Delta g d}) : Prop := recOf d ∈ s
def uses (g : Unit) (_ : {p : WordFrom Frag g // p ∈ protocols g})
    (_ : {d : St → Bool // Delta g d}) (_ : Set Rc) : Prop := True
def wholeRes (g : Unit) (p : {p : WordFrom Frag g // p ∈ protocols g}) : Res g := resource g p.val

theorem keptP_pOf (l : List Rc) : keptP (pOf l) = l.toFinset := kept_wd () l

theorem all_in_pAR (r : Rc) : r ∈ maint () pAR := by
  show r ∈ keptP (pOf [Rc.ra, Rc.rr])
  rw [keptP_pOf]
  cases r <;> decide

theorem bill_pAR : calibration () (wholeRes () pAR) = 2 := by
  show (((keptP (pOf [Rc.ra, Rc.rr])).card : ℕ) : NNReal) = 2
  rw [keptP_pOf, show ([Rc.ra, Rc.rr] : List Rc).toFinset.card = 2 from by decide]
  norm_num

/-! ### The record model, and sentence 4: an exact protocol for every family -/

theorem hbill (p : Pr ()) :
    ((calibration () (wholeRes () p) : NNReal) : ℝ) = ((keptP p).card : ℝ) :=
  NNReal.coe_natCast _

theorem hkept (p : Pr ()) : maint () p = (↑(keptP p) : Set Rc) := rfl

theorem hneed (p : Pr ()) (sigma : Set Rc) (d : Dist) (h : suff () p sigma d) :
    (↑(fam d) : Set Rc) ⊆ sigma := by
  intro r hr
  have hr' : r = recOf d := Finset.mem_singleton.mp (Finset.mem_coe.mp hr)
  rw [hr']
  exact h

/-- Sentence 4. Every family has a protocol that keeps exactly the records the family needs. -/
theorem available (S : Finset Dist) :
    ∃ p : Pr (), keptP p = S.biUnion fam ∧ ∀ d ∈ S, ∃ sigma : Set Rc,
      sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma := by
  have hk : keptP (pOf (S.biUnion fam).toList) = S.biUnion fam := by
    rw [keptP_pOf, Finset.toList_toFinset]
  refine ⟨pOf (S.biUnion fam).toList, hk, fun d hd =>
    ⟨maint () (pOf (S.biUnion fam).toList), fun _ h => h, ?_, trivial⟩⟩
  show recOf d ∈ (↑(keptP (pOf (S.biUnion fam).toList)) : Set Rc)
  rw [hk]
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_singleton_self _⟩)

/-- The family cost of the ledger on this world. -/
noncomputable abbrev fcost (S : Finset Dist) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S

/-- Family cost is the number of records the family needs. -/
theorem cost_eq_card (S : Finset Dist) : fcost S = ((S.biUnion fam).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes ()) (calibration ()) (maint ())
    (suff ()) (uses ()) keptP fam hbill hkept hneed S (available S)

theorem cost_single (d : Dist) : fcost {d} = 1 := by
  rw [cost_eq_card, Finset.singleton_biUnion]
  show ((({recOf d} : Finset Rc).card : ℕ) : ℝ) = 1
  rw [Finset.card_singleton]
  norm_num

/-- Costs are subadditive. -/
theorem cost_subadditive (S T : Finset Dist) : fcost (S ∪ T) ≤ fcost S + fcost T := by
  rw [cost_eq_card, cost_eq_card, cost_eq_card, Finset.union_biUnion]
  exact_mod_cast Finset.card_union_le _ _

/-- B05's floor: a support-novel distinction adds a record. -/
theorem floor_holds (S : Finset Dist) (d : Dist)
    (hnov : APFPaper1.Source.supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ())
      (uses ()) S d) :
    (1 : ℝ) ≤ fcost (insert d S) - fcost S := by
  have hnot : recOf d ∉ S.biUnion fam := by
    intro hmem
    obtain ⟨eta, heta, h⟩ := hnov
    obtain ⟨p, hk, hp⟩ := available S
    refine h p hp ?_ ⟨maint () p, fun _ hr => hr, ?_⟩
    · have hcS : APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ())
          (uses ()) S = ((S.biUnion fam).card : ℝ) := cost_eq_card S
      rw [hcS, hbill p, hk]
      linarith
    · show recOf d ∈ (↑(keptP p) : Set Rc)
      rw [hk]
      exact Finset.mem_coe.mpr hmem
  have hc : ((insert d S).biUnion fam).card = (S.biUnion fam).card + 1 := by
    rw [Finset.biUnion_insert]
    show ({recOf d} ∪ S.biUnion fam).card = _
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot]
  rw [cost_eq_card, cost_eq_card, hc]
  push_cast
  linarith

/-! ### B06 on the physical domain, at the extensional joint class -/

noncomputable def heldD : Finset Dist := {dAd, dRd}

/-- The occupant's alignment: it sits where both are held true and carries dA and dR. -/
noncomputable def alignR : APFB06.OriginalAlignment (K ())
    (APFB06.physicalDomain (K ()) (Delta ()) (hresp ())) where
  carrier := APFB01.physicalClass (K ()) (true, true)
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

/-- B06 on this world, with the joint class set to the extensional one. -/
theorem world_B06 :
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes calibration C actualJointR := by
  have hserve : ∀ S : Finset (APFB06.Task (K ())
      (APFB06.physicalDomain (K ()) (Delta ()) (hresp ()))),
      pAR ∈ APFB06.extensionalJoint (maint ())
        (fun p s t => suff () p s (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t))
        (fun p t s => uses () p (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t) s) S :=
    fun _ _ _ => ⟨maint () pAR, fun _ hr => hr, all_in_pAR _, trivial⟩
  have hb : calibration () (wholeRes () pAR) ≤ C () := by
    rw [bill_pAR]
    exact le_refl _
  refine ⟨⟨(), alignR⟩, Set.mem_singleton _, ?_, ?_, pAR, hserve _, (true, true), wAR_in⟩
  · exact Finset.map_nonempty.mpr ⟨dAd, Finset.mem_insert_self _ _⟩
  · refine le_trans (sInf_le ⟨pAR, hserve _, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr hb

/-- The eight declared forms on the supplied data. -/
def EightHold : Prop :=
  APF_B01_DeclaredInput (K ())
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x)) ∧
    APFB02.B02SourceMeaning (Context := Unit) (X := fun _ => St) (Q := fun g => WordFrom Frag g)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g}) (Record := fun _ => Rc)
      K Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Unit) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g}) (R := fun _ => Finset Rc)
      (Record := fun _ => Rc) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Unit) (fun g => ((C g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Unit) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g}) (R := fun _ => Finset Rc)
      (Record := fun _ => Rc) wholeRes calibration maint suff uses (fun _ _ => True)
      (fun g => ((C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes calibration C actualJointR ∧
    APFB07a.A2Selection (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K ()))
      (fun _ s => s = APFB01.physicalClass (K ()) (true, true)) (fun _ _ => (1 : ℝ))
      (fun _ => APFB01.physicalClass (K ()) (true, true)) ∧
    APFB07b.BWUniqueMinimum (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K ()))
      (fun _ s => s = APFB01.physicalClass (K ()) (true, true)) (fun _ _ => (1 : ℝ))

/-- All eight declared forms hold on the supplied data. -/
theorem eight_hold : EightHold := by
  have hdesc : ∀ f : APFB01.PhysicalState (K ()) → Prop,
      APFB01.Descends (K ()) (fun x : St => f (APFB01.physicalClass (K ()) x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, world_B06, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨fun x y h => by rw [profile_inj x y h], ⟨(true, true), (false, false), ?_⟩, pAR,
      maint () pAR, fun _ hr => hr, all_in_pAR _, trivial⟩
    rcases hd with rfl | rfl <;> decide
  · rintro ⟨⟩ d
    show 0 < fcost {d}
    rw [cost_single]
    exact one_pos
  · intro g
    show (0 : ℝ) ≤ ((2 : NNReal) : ℝ)
    exact NNReal.coe_nonneg _
  · rintro ⟨⟩
    exact ⟨one_pos, fun S d _ _ _ hnov => floor_holds S d hnov⟩
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K ()) (true, true), ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-! ### B02 with its second sentence -/

theorem every_combination_held :
    APFB02.EveryCombinationHeld (fun (d : {f : St → Bool // Delta () f}) (x : St) => d.val x) := by
  intro S v
  refine ⟨(v dAd, v dRd), fun e _ => ?_⟩
  obtain ⟨f, hf⟩ := e
  rcases hf with rfl | rfl
  · rfl
  · rfl

theorem meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun g => WordFrom Frag g)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g}) (Record := fun _ => Rc)
      K Delta maint suff uses :=
  ⟨eight_hold.2.1, fun _ => every_combination_held⟩

/-! ### The held-relation reading -/

/-- The occupant's alignment holds a relation: dR is tested and needs a record the family of dA does not
need. -/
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
  · refine ⟨1 / 2, by norm_num, fun p hserve hwin => ?_⟩
    rintro ⟨s, hs, hd⟩
    have hrr : Rc.rr ∈ keptP p := Finset.mem_coe.mp (hs hd)
    obtain ⟨s', hs', hd', _⟩ := hserve dAd (Finset.mem_singleton_self _)
    have hra : Rc.ra ∈ keptP p := Finset.mem_coe.mp (hs' hd')
    have hsub : ({Rc.ra, Rc.rr} : Finset Rc) ⊆ keptP p := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | h
      · exact hra
      · rw [Finset.mem_singleton.mp h]
        exact hrr
    have hcard : 2 ≤ (keptP p).card := le_trans (by decide) (Finset.card_le_card hsub)
    have hwin' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ fcost {dAd} + 1 / 2 := hwin
    rw [hbill p, cost_single] at hwin'
    have h2 : (2 : ℝ) ≤ ((keptP p).card : ℝ) := by exact_mod_cast hcard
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

/-! ### The record sentences, of every word -/

/-- Sentence 2. The bill of a word is the sum of the costs of the records it keeps. -/
theorem sum_holds (g : Unit) (w : WordFrom Frag g) :
    calibration g (resource g w) = ∑ r ∈ kept g w, recCost r := by
  show (((kept g w).card : ℕ) : NNReal) = ∑ _r ∈ kept g w, (1 : NNReal)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem labels_append : {g h k : Unit} → (w : Word Frag g h) → (u : Word Frag h k) →
    labels (w.append u) = labels w ++ labels u
  | _, _, _, Word.nil _, _ => rfl
  | _, _, _, Word.cons f w, u => by
      show f :: labels (w.append u) = f :: (labels w ++ labels u)
      rw [labels_append w u]

/-- Sentence 1. No step erases a record. -/
theorem keep_holds (g h k : Unit) (w : Word Frag g h) (f : Frag h k) :
    kept g ⟨h, w⟩ ⊆ kept g ⟨k, w.append (Word.single f)⟩ := by
  intro r hr
  show r ∈ (labels (w.append (Word.single f))).toFinset
  rw [labels_append, List.toFinset_append]
  exact Finset.mem_union_left _ hr

/-- Sentence 3. What a word keeps on its own, it keeps when run after another fragment. -/
theorem after_holds (g h k : Unit) (f : Frag g h) (w : Word Frag h k) :
    kept h ⟨k, w⟩ ⊆ kept g ⟨k, Word.cons f w⟩ := by
  intro r hr
  show r ∈ (f :: labels w).toFinset
  rw [List.toFinset_cons]
  exact Finset.mem_insert_of_mem hr

theorem capacity_holds (g a : Unit) (_ : Word Frag g a) : C g ≤ C a := le_refl _

/-- The empty word keeps no record. -/
theorem empty_keeps_nothing (g : Unit) : kept g (nullWord g) = ∅ := rfl

/-! ### What the sentences give here -/

/-- C3 holds: an initial segment of a continuation is a continuation. -/
theorem prefix_restriction_holds (g : Unit) (x : Raw g) (v w : WordFrom Frag g)
    (hpre : IsPrefix v w) (hw : K g x w) : K g x v :=
  cont_prefix_of_sum_and_keep (Rec := fun _ => Rc) step resource calibration C kept
    (fun _ => recCost) sum_holds keep_holds g x v w hpre hw

/-- C1 holds: the empty word is a continuation from every state. -/
theorem identity_holds (g : Unit) (x : Raw g) : K g x (nullWord g) :=
  (cont_identity_of_sum (Rec := fun _ => Rc) step resource calibration C kept (fun _ => recCost)
    sum_holds g x (empty_keeps_nothing g)).1

/-- W-her holds: a contiguous subword of a continuation is a continuation from some state. -/
theorem subword_heredity_holds :
    SubwordHeredity K (fun g h M => ∃ x : Raw g, K g x ⟨h, M⟩) :=
  subwordHeredity_of_sum_and_keeps step resource calibration C kept recCost sum_holds keep_holds
    after_holds capacity_holds

end APFB06.ReadingsWorld

#print axioms APFB06.ReadingsWorld.eight_hold
#print axioms APFB06.ReadingsWorld.meets_B02_r2
#print axioms APFB06.ReadingsWorld.alignments_hold_relation
#print axioms APFB06.ReadingsWorld.available
#print axioms APFB06.ReadingsWorld.cost_eq_card
#print axioms APFB06.ReadingsWorld.cost_subadditive
#print axioms APFB06.ReadingsWorld.sum_holds
#print axioms APFB06.ReadingsWorld.keep_holds
#print axioms APFB06.ReadingsWorld.after_holds
#print axioms APFB06.ReadingsWorld.prefix_restriction_holds
#print axioms APFB06.ReadingsWorld.identity_holds
#print axioms APFB06.ReadingsWorld.subword_heredity_holds
#print axioms APFB06.ReadingsWorld.word_fixes_state
