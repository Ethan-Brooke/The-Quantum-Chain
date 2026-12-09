/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFB06_shared_world
title: One supplied world in which two families share a record and a hold moves every state, and which still meets the eight declared forms, B02 with its second sentence, the joint class, the held-relation reading, the four record sentences and the two hold readings
inputs_revision: 2026-11-14.1 (the eight declared forms as encoded, with B02 also in the builder seat's
 proposed form Def_APF_B02_DeclaredInput_r2_proposed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as for Thm_APFB06_moving_world, of which this is the version with a shared record. The author,
 2026-11-13 17:30 HST, to the builder seat: "Can families overlap? I think so....". The author, 2026-11-14
 15:43 HST: "Proceed", on this seat's proposal to build the two thin spots of pass 14. No paper or codebank
 file was reopened: the pass adds no physical statement.
consumes_inputs: none as hypotheses. Declared forms and readings are PROVED of supplied data, which
 certifies nothing about the physical inputs.
the world (APFB06.SharedWorld): the moving world with a third record, rs, that both distinctions need. One
 context. Four raw states, two distinctions dA and dR. Records ra, rr, rs. dA needs ra and rs; dR needs rr
 and rs. Four fragments: one for each record, and the hold. The fragment for ra runs where dA is held true,
 the one for rr where dR is held true, the one for rs anywhere; each leaves the state. The hold is the
 quarter turn of the pair and keeps no record of its own. A word keeps the records its fragments keep; its
 bill is the number of records kept; capacity 3; floor 1. Every word is a protocol. The occupant sits where
 both distinctions are held true and carries both.
statement: everything proved of the moving world, with the same theorem names, and: (cost_single) each
 distinction alone costs 2; (cost_pair) the two together cost 3; (shared_cost_pair) so the two one-member
 families share a cost of 1, the cost of the record both need.
reading: the adopted readings are consistent with families that overlap in what they need. Here the shared
 cost equals the floor: the pair costs less than the sum of its parts, and exactly one part plus the floor.
not_claimed: that the readings are true or follow from the declared forms; that physical families overlap;
 anything about how much they share. "The parts share less than the floor" is false of this world (they
 share exactly the floor) and stays a named hypothesis. The hold is free here; the occupant is not followed
 along the hold; A2's protocol binding and the continuity clause are not checked.
-/
import Definitions.Def_APFPaper5_Worlds_TwoObjects
import Definitions.Def_APFB06_ExtensionalJoint
import Definitions.Def_APFB06_AlignmentHoldsRelation
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Definitions.Def_APFB02_HoldOnDistinctions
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

namespace APFB06.SharedWorld

/-- The records. -/
inductive Rc
  | ra | rr | rs
  deriving DecidableEq

instance : Fintype Rc := ⟨{Rc.ra, Rc.rr, Rc.rs}, fun r => by cases r <;> decide⟩

/-- The fragments: `some r` keeps the record r; `none` is the hold. -/
abbrev Frag : Unit → Unit → Type := fun _ _ => Option Rc

/-- Raw states: the side of dA, then the side of dR. -/
abbrev St : Type := Bool × Bool

abbrev Raw : Unit → Type := fun _ => St
abbrev Res : Unit → Type := fun _ => Finset Rc

/-- The quarter turn of the pair: dA comes to read what dR read, and dR what dA read, turned over. -/
def turn : St → St := fun x => (x.2, !x.1)

/-- Where a fragment can run: a record is kept where its distinction is held true; the hold runs
everywhere. -/
def runs : Option Rc → St → Prop
  | some .ra, x => x.1 = true
  | some .rr, x => x.2 = true
  | some .rs, _ => True
  | none, _ => True

/-- What a fragment does to the state: keeping a record leaves it; the hold turns it. -/
def act : Option Rc → St → St
  | some _, x => x
  | none, x => turn x

def step : (g h : Unit) → Frag g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

/-- The fragments of a word, in execution order. -/
def labels : {g h : Unit} → Word Frag g h → List (Option Rc)
  | _, _, Word.nil _ => []
  | _, _, Word.cons f w => f :: labels w

/-- What a word keeps: the records its fragments keep. The hold keeps none of its own. -/
def kept (g : Unit) (w : WordFrom Frag g) : Finset Rc :=
  Finset.univ.filter (fun r => some r ∈ labels w.2)

theorem mem_kept (g : Unit) (w : WordFrom Frag g) (r : Rc) :
    r ∈ kept g w ↔ some r ∈ labels w.2 := by
  show r ∈ Finset.univ.filter (fun r => some r ∈ labels w.2) ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem card_kept_le (g : Unit) (w : WordFrom Frag g) : (kept g w).card ≤ 3 :=
  le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by decide)

def resource : (g : Unit) → WordFrom Frag g → Res g := fun g w => kept g w
def calibration : (g : Unit) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)
def C : Unit → NNReal := fun _ => 3

/-- Each record costs 1. -/
def recCost : Rc → NNReal := fun _ => 1

abbrev K : (g : Unit) → Raw g → WordFrom Frag g → Prop := Cont step resource calibration C

/-- Every word is within budget: there are only three records. -/
theorem in_budget (g : Unit) (w : WordFrom Frag g) : calibration g (resource g w) ≤ C g := by
  show (((kept g w).card : ℕ) : NNReal) ≤ 3
  have h := card_kept_le g w
  exact_mod_cast h

/-! ### Words from lists of fragments -/

def wordOf : (g : Unit) → List (Option Rc) → Word Frag g g
  | g, [] => Word.nil g
  | g, f :: l => Word.cons (g := g) (h := g) (k := g) f (wordOf g l)

theorem labels_wordOf (g : Unit) (l : List (Option Rc)) : labels (wordOf g l) = l := by
  induction l with
  | nil => rfl
  | cons f l ih =>
      show f :: labels (wordOf g l) = f :: l
      rw [ih]

/-- The word with the listed fragments, in that order. -/
def wd (g : Unit) (l : List (Option Rc)) : WordFrom Frag g := ⟨g, wordOf g l⟩

theorem labels_wd (g : Unit) (l : List (Option Rc)) : labels (wd g l).2 = l := labels_wordOf g l

/-- The word made of the fragments for the listed records keeps exactly those records. -/
theorem kept_wd (g : Unit) (l : List Rc) : kept g (wd g (l.map some)) = l.toFinset := by
  ext r
  rw [mem_kept, labels_wd, List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨a, ha, hEq⟩ := List.mem_map.mp h
    rw [← Option.some.inj hEq]
    exact ha
  · intro h
    exact List.mem_map.mpr ⟨r, h, rfl⟩

theorem wA_in_iff (x : St) : K () x (wd () [some Rc.ra]) ↔ x.1 = true := by
  constructor
  · rintro ⟨⟨_, _, ⟨hr, _⟩, _⟩, _⟩
    exact hr
  · intro h
    exact ⟨⟨x, x, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

theorem wR_in_iff (x : St) : K () x (wd () [some Rc.rr]) ↔ x.2 = true := by
  constructor
  · rintro ⟨⟨_, _, ⟨hr, _⟩, _⟩, _⟩
    exact hr
  · intro h
    exact ⟨⟨x, x, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

/-- Where both distinctions are held true, the word keeping both records is a continuation. -/
theorem wAR_in : K () (true, true) (wd () [some Rc.ra, some Rc.rr, some Rc.rs]) :=
  ⟨⟨(true, true), (true, true), ⟨rfl, rfl⟩, (true, true), ⟨rfl, rfl⟩, (true, true), ⟨trivial, rfl⟩, rfl⟩,
    in_budget _ _⟩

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
def fam (d : Dist) : Finset Rc := {recOf d, Rc.rs}

theorem recOf_ne_rs (d : Dist) : recOf d ≠ Rc.rs := by
  show cond (d.val (true, false)) Rc.ra Rc.rr ≠ Rc.rs
  cases d.val (true, false) <;> decide

/-! ### Protocols: every word -/

def protocols : (g : Unit) → Set (WordFrom Frag g) := fun _ => Set.univ

abbrev Pr (g : Unit) : Type := {p : WordFrom Frag g // p ∈ protocols g}

def pOf (l : List Rc) : Pr () := ⟨wd () (l.map some), Set.mem_univ _⟩

/-- The protocol keeping both records. -/
def pAR : Pr () := pOf [Rc.ra, Rc.rr, Rc.rs]

def keptP (p : Pr ()) : Finset Rc := kept () p.val

def maint (g : Unit) (p : {p : WordFrom Frag g // p ∈ protocols g}) : Set Rc := ↑(kept g p.val)
def suff (g : Unit) (_ : {p : WordFrom Frag g // p ∈ protocols g}) (s : Set Rc)
    (d : {d : St → Bool // Delta g d}) : Prop := recOf d ∈ s ∧ Rc.rs ∈ s
def uses (g : Unit) (_ : {p : WordFrom Frag g // p ∈ protocols g})
    (_ : {d : St → Bool // Delta g d}) (_ : Set Rc) : Prop := True
def wholeRes (g : Unit) (p : {p : WordFrom Frag g // p ∈ protocols g}) : Res g := resource g p.val

theorem keptP_pOf (l : List Rc) : keptP (pOf l) = l.toFinset := kept_wd () l

theorem all_in_pAR (r : Rc) : r ∈ maint () pAR := by
  show r ∈ keptP (pOf [Rc.ra, Rc.rr, Rc.rs])
  rw [keptP_pOf]
  cases r <;> decide

theorem bill_pAR : calibration () (wholeRes () pAR) = 3 := by
  show (((keptP (pOf [Rc.ra, Rc.rr, Rc.rs])).card : ℕ) : NNReal) = 3
  rw [keptP_pOf, show ([Rc.ra, Rc.rr, Rc.rs] : List Rc).toFinset.card = 3 from by decide]
  norm_num

/-! ### The record model, and sentence 4: an exact protocol for every family -/

theorem hbill (p : Pr ()) :
    ((calibration () (wholeRes () p) : NNReal) : ℝ) = ((keptP p).card : ℝ) :=
  NNReal.coe_natCast _

theorem hkept (p : Pr ()) : maint () p = (↑(keptP p) : Set Rc) := rfl

theorem hneed (p : Pr ()) (sigma : Set Rc) (d : Dist) (h : suff () p sigma d) :
    (↑(fam d) : Set Rc) ⊆ sigma := by
  intro r hr
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr) with hr' | hr'
  · rw [hr']
    exact h.1
  · rw [Finset.mem_singleton.mp hr']
    exact h.2

/-- Sentence 4. Every family has a protocol that keeps exactly the records the family needs. -/
theorem available (S : Finset Dist) :
    ∃ p : Pr (), keptP p = S.biUnion fam ∧ ∀ d ∈ S, ∃ sigma : Set Rc,
      sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma := by
  have hk : keptP (pOf (S.biUnion fam).toList) = S.biUnion fam := by
    rw [keptP_pOf, Finset.toList_toFinset]
  refine ⟨pOf (S.biUnion fam).toList, hk, fun d hd =>
    ⟨maint () (pOf (S.biUnion fam).toList), fun _ h => h, ?_, trivial⟩⟩
  have h1 : recOf d ∈ S.biUnion fam := Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_insert_self _ _⟩
  have h2 : Rc.rs ∈ S.biUnion fam :=
    Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  show recOf d ∈ (↑(keptP (pOf (S.biUnion fam).toList)) : Set Rc) ∧
    Rc.rs ∈ (↑(keptP (pOf (S.biUnion fam).toList)) : Set Rc)
  rw [hk]
  exact ⟨Finset.mem_coe.mpr h1, Finset.mem_coe.mpr h2⟩

/-- The family cost of the ledger on this world. -/
noncomputable abbrev fcost (S : Finset Dist) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S

/-- Family cost is the number of records the family needs. -/
theorem cost_eq_card (S : Finset Dist) : fcost S = ((S.biUnion fam).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes ()) (calibration ()) (maint ())
    (suff ()) (uses ()) keptP fam hbill hkept hneed S (available S)

theorem cost_single (d : Dist) : fcost {d} = 2 := by
  rw [cost_eq_card, Finset.singleton_biUnion]
  show ((({recOf d, Rc.rs} : Finset Rc).card : ℕ) : ℝ) = 2
  rw [Finset.card_pair (recOf_ne_rs d)]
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
    · obtain ⟨d', hd', _⟩ := Finset.mem_biUnion.mp hmem
      have hrs : Rc.rs ∈ S.biUnion fam :=
        Finset.mem_biUnion.mpr ⟨d', hd', Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      show recOf d ∈ (↑(keptP p) : Set Rc) ∧ Rc.rs ∈ (↑(keptP p) : Set Rc)
      rw [hk]
      exact ⟨Finset.mem_coe.mpr hmem, Finset.mem_coe.mpr hrs⟩
  have hc : (S.biUnion fam).card + 1 ≤ ((insert d S).biUnion fam).card := by
    rw [Finset.biUnion_insert, ← Finset.card_insert_of_notMem hnot]
    apply Finset.card_le_card
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ hr'
  rw [cost_eq_card, cost_eq_card]
  have hc' : ((S.biUnion fam).card : ℝ) + 1 ≤ (((insert d S).biUnion fam).card : ℝ) := by
    exact_mod_cast hc
  linarith

/-- The two distinctions together cost 3: their own records and the one they share. -/
theorem cost_pair : fcost ({dAd} ∪ {dRd}) = 3 := by
  rw [cost_eq_card, Finset.union_biUnion, Finset.singleton_biUnion, Finset.singleton_biUnion,
    show (fam dAd ∪ fam dRd).card = 3 from by decide]
  norm_num

/-- The two one-member families overlap: they share a cost of 1, the cost of the record both need. -/
theorem shared_cost_pair : fcost {dAd} + fcost {dRd} - fcost ({dAd} ∪ {dRd}) = 1 := by
  rw [cost_single, cost_single, cost_pair]
  norm_num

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
    fun _ _ _ => ⟨maint () pAR, fun _ hr => hr, ⟨all_in_pAR _, all_in_pAR _⟩, trivial⟩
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
      maint () pAR, fun _ hr => hr, ⟨all_in_pAR _, all_in_pAR _⟩, trivial⟩
    rcases hd with rfl | rfl <;> decide
  · rintro ⟨⟩ d
    show 0 < fcost {d}
    rw [cost_single]
    norm_num
  · intro g
    show (0 : ℝ) ≤ ((3 : NNReal) : ℝ)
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
    have hrr : Rc.rr ∈ keptP p := Finset.mem_coe.mp (hs hd.1)
    have hrs : Rc.rs ∈ keptP p := Finset.mem_coe.mp (hs hd.2)
    obtain ⟨s', hs', hd', _⟩ := hserve dAd (Finset.mem_singleton_self _)
    have hra : Rc.ra ∈ keptP p := Finset.mem_coe.mp (hs' hd'.1)
    have hsub : ({Rc.ra, Rc.rr, Rc.rs} : Finset Rc) ⊆ keptP p := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | h
      · exact hra
      · rcases Finset.mem_insert.mp h with rfl | h'
        · exact hrr
        · rw [Finset.mem_singleton.mp h']
          exact hrs
    have hcard : 3 ≤ (keptP p).card := le_trans (by decide) (Finset.card_le_card hsub)
    have hwin' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ fcost {dAd} + 1 / 2 := hwin
    rw [hbill p, cost_single] at hwin'
    have h3 : (3 : ℝ) ≤ ((keptP p).card : ℝ) := by exact_mod_cast hcard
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
  rw [mem_kept] at hr ⊢
  show some r ∈ labels (w.append (Word.single f))
  rw [labels_append]
  exact List.mem_append.mpr (Or.inl hr)

/-- Sentence 3. What a word keeps on its own, it keeps when run after another fragment. -/
theorem after_holds (g h k : Unit) (f : Frag g h) (w : Word Frag h k) :
    kept h ⟨k, w⟩ ⊆ kept g ⟨k, Word.cons f w⟩ := by
  intro r hr
  rw [mem_kept] at hr ⊢
  show some r ∈ f :: labels w
  exact List.mem_cons.mpr (Or.inr hr)

theorem capacity_holds (g a : Unit) (_ : Word Frag g a) : C g ≤ C a := le_refl _

/-- The empty word keeps no record. -/
theorem empty_keeps_nothing (g : Unit) : kept g (nullWord g) = ∅ := by
  ext r
  rw [mem_kept]
  constructor
  · intro h
    have h' : some r ∈ ([] : List (Option Rc)) := h
    cases h'
  · intro h
    exact absurd h (by simp)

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

/-! ### The hold: something moves -/

/-- The hold, as a word: the one fragment that keeps no record of its own. -/
def hold : WordFrom Frag () := wd () [none]

/-- The hold takes a state to its quarter turn, and nowhere else. -/
theorem hold_acts (x y : St) : Executes step hold.2 x y ↔ y = turn x := by
  constructor
  · rintro ⟨y', ⟨_, hy'⟩, hnil⟩
    have h1 : y' = turn x := hy'
    have h2 : y' = y := hnil
    exact h2.symm.trans h1
  · intro h
    exact ⟨turn x, ⟨trivial, rfl⟩, h.symm⟩

/-- The hold is a continuation from every state. -/
theorem hold_admitted (x : St) : K () x hold :=
  ⟨⟨turn x, (hold_acts x _).mpr rfl⟩, in_budget _ _⟩

/-- The hold moves every state. -/
theorem turn_ne (x : St) : turn x ≠ x := by
  obtain ⟨a, r⟩ := x
  cases a <;> cases r <;> decide

/-- Two holds do not bring a state back. -/
theorem turn_turn_ne (x : St) : turn (turn x) ≠ x := by
  obtain ⟨a, r⟩ := x
  cases a <;> cases r <;> decide

/-- Each hold changes the side of exactly one of the two distinctions. -/
theorem turn_one_opposition (x : St) :
    (dA (turn x) = dA x ∧ dR (turn x) ≠ dR x) ∨ (dA (turn x) ≠ dA x ∧ dR (turn x) = dR x) := by
  obtain ⟨a, r⟩ := x
  cases a <;> cases r <;> decide

/-- The hold erases no record: a word followed by the hold keeps what the word kept. -/
theorem hold_erases_no_record (g h : Unit) (w : Word Frag g h) :
    kept g ⟨h, w⟩ ⊆ kept g ⟨h, w.append (Word.single (none : Frag h h))⟩ :=
  keep_holds g h h w none

/-! ### The two hold readings, of every word -/

/-- What a list of fragments does to the state, in order. -/
def runAll : List (Option Rc) → St → St
  | [], x => x
  | f :: l, x => runAll l (act f x)

/-- A word that runs from a state ends where its fragments take that state. -/
theorem word_acts : {g h : Unit} → (w : Word Frag g h) → (x y : St) →
    Executes step w x y → y = runAll (labels w) x
  | _, _, Word.nil _, _, _, h => h.symm
  | _, _, Word.cons f w, x, y, h => by
      obtain ⟨y', ⟨_, hy'⟩, hrest⟩ := h
      subst hy'
      exact word_acts w _ y hrest

/-- How a distinction reads a state. -/
abbrev reads : Dist → St → Bool := fun d x => d.val x

/-- One fragment draws nothing: after it each distinction reads what one of the two read before, one way
round or the other. -/
theorem act_draws_nothing (f : Option Rc) (e : Dist) :
    ∃ (e' : Dist) (c : Bool), ∀ x : St, reads e (act f x) = xor c (reads e' x) := by
  cases f with
  | some r => exact ⟨e, false, fun x => (Bool.false_xor _).symm⟩
  | none =>
      obtain ⟨d, hd⟩ := e
      rcases hd with rfl | rfl
      · exact ⟨dRd, false, fun x => (Bool.false_xor _).symm⟩
      · exact ⟨dAd, true, fun x => (Bool.true_xor _).symm⟩

/-- No word draws anything. -/
theorem nothing_drawn (l : List (Option Rc)) : APFB02.NothingDrawn reads (runAll l) := by
  induction l with
  | nil => exact fun d => ⟨d, false, fun x => (Bool.false_xor _).symm⟩
  | cons f l ih =>
      intro d
      obtain ⟨e, b, he⟩ := ih d
      obtain ⟨e', c, he'⟩ := act_draws_nothing f e
      refine ⟨e', xor b c, fun x => ?_⟩
      show reads d (runAll l (act f x)) = xor (xor b c) (reads e' x)
      rw [he (act f x), he' x, Bool.xor_assoc]

theorem act_surjective (f : Option Rc) (z : St) : ∃ x : St, act f x = z := by
  cases f with
  | some r => exact ⟨z, rfl⟩
  | none =>
      refine ⟨(!z.2, z.1), ?_⟩
      obtain ⟨a, r⟩ := z
      cases a <;> cases r <;> rfl

/-- B02's second sentence is still true of the states any word leads to. -/
theorem still_held_after (l : List (Option Rc)) : APFB02.StillHeldAfter reads (runAll l) := by
  induction l with
  | nil => exact every_combination_held
  | cons f l ih =>
      intro S v
      obtain ⟨z, hz⟩ := ih S v
      obtain ⟨x, hx⟩ := act_surjective f z
      refine ⟨x, fun d hd => ?_⟩
      show reads d (runAll l (act f x)) = v d
      rw [hx]
      exact hz d hd

/-- Every word that runs induces a map on states that meets both hold readings. -/
theorem every_word_meets_the_hold_readings {g h : Unit} (w : Word Frag g h) :
    (∀ x y : St, Executes step w x y → y = runAll (labels w) x) ∧
      APFB02.NothingDrawn reads (runAll (labels w)) ∧
      APFB02.StillHeldAfter reads (runAll (labels w)) :=
  ⟨word_acts w, nothing_drawn _, still_held_after _⟩

/-- The map of the hold is the quarter turn, which fixes no state. -/
theorem hold_map : runAll (labels hold.2) = turn := by
  funext x
  show runAll (labels (wordOf () [none])) x = turn x
  rw [labels_wordOf]
  rfl

end APFB06.SharedWorld

#print axioms APFB06.SharedWorld.eight_hold
#print axioms APFB06.SharedWorld.meets_B02_r2
#print axioms APFB06.SharedWorld.alignments_hold_relation
#print axioms APFB06.SharedWorld.available
#print axioms APFB06.SharedWorld.cost_eq_card
#print axioms APFB06.SharedWorld.cost_subadditive
#print axioms APFB06.SharedWorld.cost_pair
#print axioms APFB06.SharedWorld.shared_cost_pair
#print axioms APFB06.SharedWorld.sum_holds
#print axioms APFB06.SharedWorld.keep_holds
#print axioms APFB06.SharedWorld.after_holds
#print axioms APFB06.SharedWorld.prefix_restriction_holds
#print axioms APFB06.SharedWorld.identity_holds
#print axioms APFB06.SharedWorld.subword_heredity_holds
#print axioms APFB06.SharedWorld.hold_acts
#print axioms APFB06.SharedWorld.hold_admitted
#print axioms APFB06.SharedWorld.turn_ne
#print axioms APFB06.SharedWorld.turn_turn_ne
#print axioms APFB06.SharedWorld.turn_one_opposition
#print axioms APFB06.SharedWorld.every_word_meets_the_hold_readings
#print axioms APFB06.SharedWorld.hold_map
