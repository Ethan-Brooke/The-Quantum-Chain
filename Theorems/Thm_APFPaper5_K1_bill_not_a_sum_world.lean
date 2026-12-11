/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-15; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper5_K1_bill_not_a_sum_world
title: A world where all eight declared forms hold and no costs of records make the bill a sum over the records kept; the pair is still a counted family and K1's typed conditions hold for its score
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-15 06:55 HST: "1", in answer to this seat's "1. Derive the record ledger item by
 item from the eight." And 07:00 HST: "Would like the goal here to be adding the work to our p2m
 foundation… thinking it would be ideal to bolt on the Ks to that model? The goal is a P2m that takes us
 from first principals to quantum and gauge form". Read as: state the K layer on the foundation's own
 data. RULING_ledger_item_by_item_and_the_goal_2026-11-15.
 Paper 1 Supplement v9.28:1964: the calibration map and its additivity are "physical model inputs, not
 universal conclusions of the ledger formalism"; 2391-2399: the trigger conditions are not additional
 physical laws; 2197-2221: resource loads form a preordered monoid and a calibration is monotone, with no
 additivity asked. Codebank apf/core.py check_L_cost: ledger completeness (C1) is recorded there as a
 postulate and is not executed.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
the world (APFB06.OverheadWorld): the residue world without its third record. Copied from
 Thm_APFB06_subadditivity_worlds (APFB06.ResidueWorld, the block from its states to eight_hold) with one
 change: the record type has ra and rb only. So the pair's protocol keeps exactly ra and rb and bills 3,
 while the protocol keeping ra bills 1 and the protocol keeping rb bills 1.
theorems:
 - (eight_hold, meets_B02_r2) all eight declared forms hold, B06 at the extensional joint class on the
   physical domain, B02 with its second sentence.
 - (keeps_iff_mem_kept, maint_eq_kept) what a protocol maintains is a finite set.
 - (no_record_costs) no assignment of costs to the records, of either sign, makes every bill the sum of
   the costs of the records kept.
 - (pair_counted_first_typed, pair_is_counted_leastBill) the pair is a counted family, ra being dA's own
   record and rb dB's, each with least bill at least 1.
 - (world_meets_eight_without_a_book_and_counted_pair_meets_K1) the above together, with K1's typed
   conditions for the pair's score.
reading: "a protocol's bill is the sum of the costs of the records it keeps" is independent of the eight
 declared forms as encoded. Consistent: every earlier world of this seat. Not entailed: this world. This
 closes guard 3 of pass 28 (MEMO_pullbacks_pass28: a world meeting all eight in which the bill is not a
 sum was owed). K1's typed conditions for a counted family do not need the sentence.
not claimed: that this world is a physical context; independence for the physical inputs as the author
 means them; that no reading of the eight gives additivity under further conditions (the Supplement's
 factorized-support theorem does, under its own hypotheses). The least bill is NOT RULED. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Theorems.Thm_APFPaper5_K1_on_source_data
import Theorems.Thm_APFB06_subadditivity_worlds
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Source APFPaper5.K1

/-! ### The overhead world: the residue world without its third record -/

namespace APFB06.OverheadWorld

inductive St
  | a | b | c | e
  deriving DecidableEq

/-- The processes: the protocol for dA, the protocol for dB, the protocol for both. -/
inductive Pr
  | pa | pb | pab
  deriving DecidableEq

/-- The records: one for dA, one for dB. There is no third record. -/
inductive Rc
  | ra | rb
  deriving DecidableEq

/-- The continuation relation. State a admits every process, state b the pair's process only, state c
none, state e the process for dA only. -/
def cont : St → Pr → Prop
  | .a, _ => True
  | .b, q => q = Pr.pab
  | .c, _ => False
  | .e, q => q = Pr.pa

theorem cont_inj (x y : St) (h : cont x = cont y) : x = y := by
  have hab : cont St.a ≠ cont St.b := fun h => by
    have h' : Pr.pa = Pr.pab := Eq.mp (congrFun h Pr.pa) trivial
    cases h'
  have hac : cont St.a ≠ cont St.c := fun h =>
    show False from Eq.mp (congrFun h Pr.pa) trivial
  have hbc : cont St.b ≠ cont St.c := fun h =>
    show False from Eq.mp (congrFun h Pr.pab) rfl
  have hae : cont St.a ≠ cont St.e := fun h => by
    have h' : Pr.pab = Pr.pa := Eq.mp (congrFun h Pr.pab) trivial
    cases h'
  have hbe : cont St.b ≠ cont St.e := fun h => by
    have h' : Pr.pab = Pr.pa := Eq.mp (congrFun h Pr.pab) rfl
    cases h'
  have hce : cont St.c ≠ cont St.e := fun h =>
    show False from Eq.mpr (congrFun h Pr.pa) rfl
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

abbrev K : (g : Unit) → St → Pr → Prop := fun _ => cont

/-- True at a and e. -/
def dA : St → Bool
  | .a => true
  | .e => true
  | _ => false

/-- True at a and b. -/
def dB : St → Bool
  | .a => true
  | .b => true
  | _ => false

/-- The distinction domain: dA and dB. -/
abbrev Delta : (g : Unit) → (St → Bool) → Prop := fun _ d => d = dA ∨ d = dB

noncomputable instance instDecEqDomain (g : Unit) : DecidableEq {d : St → Bool // Delta g d} :=
  Classical.decEq _

abbrev Dist : Type := {d : St → Bool // Delta () d}

theorem hresp (g : Unit) (d : {d : St → Bool // Delta g d}) (x y : St) (h : K g x = K g y) :
    d.val x = d.val y := by
  rw [cont_inj x y h]

def dAd : Dist := ⟨dA, Or.inl rfl⟩
def dBd : Dist := ⟨dB, Or.inr rfl⟩

theorem dBd_ne_dAd : dBd ≠ dAd := fun h =>
  Bool.noConfusion (show true = false from congrArg (fun d : Dist => d.val St.b) h)

/-- The protocols: all three processes. -/
def protocols : (g : Unit) → Set Pr := fun _ => Set.univ

def pA : {p : Pr // p ∈ protocols ()} := ⟨Pr.pa, Set.mem_univ _⟩
def pB : {p : Pr // p ∈ protocols ()} := ⟨Pr.pb, Set.mem_univ _⟩
def pAB : {p : Pr // p ∈ protocols ()} := ⟨Pr.pab, Set.mem_univ _⟩

/-- What each protocol keeps. -/
def keeps : Pr → Rc → Prop
  | .pa, r => r = Rc.ra
  | .pb, r => r = Rc.rb
  | .pab, _ => True

/-- A distinction's record, read off its value at b: ra for dA, rb for dB. -/
def recOfB : Bool → Rc
  | false => Rc.ra
  | true => Rc.rb

def maint (g : Unit) (p : {p : Pr // p ∈ protocols g}) : Set Rc := {r | keeps p.val r}
def suff (g : Unit) (_ : {p : Pr // p ∈ protocols g}) (s : Set Rc)
    (d : {d : St → Bool // Delta g d}) : Prop := recOfB (d.val St.b) ∈ s
def uses (g : Unit) (_ : {p : Pr // p ∈ protocols g}) (d : {d : St → Bool // Delta g d})
    (s : Set Rc) : Prop := recOfB (d.val St.b) ∈ s
def wholeRes (g : Unit) (p : {p : Pr // p ∈ protocols g}) : Pr := p.val
def calibration (_ : Unit) : Pr → NNReal
  | .pa => 1
  | .pb => 1
  | .pab => 3
def C : Unit → NNReal := fun _ => 3

theorem serves_iff (p : {p : Pr // p ∈ protocols ()}) (d : Dist) :
    (∃ sigma : Set Rc, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma) ↔
      keeps p.val (recOfB (d.val St.b)) :=
  ⟨fun ⟨_, hs, hd, _⟩ => hs hd, fun h => ⟨maint () p, fun _ hr => hr, h, h⟩⟩

abbrev ServesFam (p : {p : Pr // p ∈ protocols ()}) (S : Finset Dist) : Prop :=
  ∀ d ∈ S, ∃ sigma : Set Rc, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma

theorem servesAll (S : Finset Dist) : ServesFam pAB S :=
  fun d _ => (serves_iff pAB d).mpr trivial

noncomputable abbrev cost (S : Finset Dist) : ℝ :=
  familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S

abbrev billSet (S : Finset Dist) : Set ℝ :=
  {c : ℝ | ∃ p : {p : Pr // p ∈ protocols ()},
    ServesFam p S ∧ ((calibration () (wholeRes () p) : NNReal) : ℝ) = c}

theorem cost_eq (S : Finset Dist) : cost S = sInf (billSet S) := rfl

theorem bill_pA : ((calibration () (wholeRes () pA) : NNReal) : ℝ) = 1 := by
  show ((1 : NNReal) : ℝ) = 1
  exact NNReal.coe_one

theorem bill_pB : ((calibration () (wholeRes () pB) : NNReal) : ℝ) = 1 := by
  show ((1 : NNReal) : ℝ) = 1
  exact NNReal.coe_one

theorem bill_pAB : ((calibration () (wholeRes () pAB) : NNReal) : ℝ) = 3 := by
  show ((3 : NNReal) : ℝ) = 3
  norm_num

theorem bill_ge_one (p : {p : Pr // p ∈ protocols ()}) :
    (1 : ℝ) ≤ ((calibration () (wholeRes () p) : NNReal) : ℝ) := by
  obtain ⟨q, hq⟩ := p
  cases q
  · exact le_of_eq bill_pA.symm
  · exact le_of_eq bill_pB.symm
  · have h : ((calibration () (wholeRes () (⟨Pr.pab, hq⟩ : {p : Pr // p ∈ protocols ()})) : NNReal) : ℝ)
        = 3 := bill_pAB
    rw [h]
    norm_num

/-- A protocol that keeps both members' records is the pair's protocol and bills 3. -/
theorem bill_of_both (p : {p : Pr // p ∈ protocols ()}) (h1 : keeps p.val Rc.ra)
    (h2 : keeps p.val Rc.rb) : ((calibration () (wholeRes () p) : NNReal) : ℝ) = 3 := by
  obtain ⟨q, hq⟩ := p
  cases q
  · have h2' : Rc.rb = Rc.ra := h2
    cases h2'
  · have h1' : Rc.ra = Rc.rb := h1
    cases h1'
  · exact bill_pAB

theorem billSet_nonempty (S : Finset Dist) : (billSet S).Nonempty := ⟨_, pAB, servesAll S, rfl⟩

theorem billSet_bdd (S : Finset Dist) : BddBelow (billSet S) :=
  ⟨0, by rintro c ⟨p, _, rfl⟩; exact NNReal.coe_nonneg _⟩

theorem one_le_cost (S : Finset Dist) : 1 ≤ cost S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty S) ?_
  rintro c ⟨p, _, rfl⟩
  exact bill_ge_one p

theorem cost_le_three (S : Finset Dist) : cost S ≤ 3 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pAB, servesAll S, bill_pAB⟩

theorem servesA (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = false) : ServesFam pA S :=
  fun d hd => (serves_iff pA d).mpr (by rw [h d hd]; exact (rfl : Rc.ra = Rc.ra))

theorem servesB (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = true) : ServesFam pB S :=
  fun d hd => (serves_iff pB d).mpr (by rw [h d hd]; exact (rfl : Rc.rb = Rc.rb))

theorem cost_le_one_of_allA (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = false) : cost S ≤ 1 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pA, servesA S h, bill_pA⟩

theorem cost_le_one_of_allB (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = true) : cost S ≤ 1 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pB, servesB S h, bill_pB⟩

theorem keeps_ra_of_serves (p : {p : Pr // p ∈ protocols ()}) (S : Finset Dist) (hp : ServesFam p S)
    (d : Dist) (hd : d ∈ S) (hdb : d.val St.b = false) : keeps p.val Rc.ra := by
  have h := (serves_iff p d).mp (hp d hd)
  rw [hdb] at h
  exact h

theorem keeps_rb_of_serves (p : {p : Pr // p ∈ protocols ()}) (S : Finset Dist) (hp : ServesFam p S)
    (d : Dist) (hd : d ∈ S) (hdb : d.val St.b = true) : keeps p.val Rc.rb := by
  have h := (serves_iff p d).mp (hp d hd)
  rw [hdb] at h
  exact h

theorem three_le_cost (S : Finset Dist) (hA : ∃ d ∈ S, d.val St.b = false)
    (hB : ∃ d ∈ S, d.val St.b = true) : 3 ≤ cost S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty S) ?_
  rintro c ⟨p, hp, rfl⟩
  obtain ⟨d, hd, hdb⟩ := hA
  obtain ⟨e, he, heb⟩ := hB
  exact le_of_eq (bill_of_both p (keeps_ra_of_serves p S hp d hd hdb)
    (keeps_rb_of_serves p S hp e he heb)).symm

theorem exists_false_of_not_all_true (S : Finset Dist) (h : ¬ ∀ e ∈ S, e.val St.b = true) :
    ∃ e ∈ S, e.val St.b = false := by
  by_contra hne
  apply h
  intro e he
  apply eq_true_of_ne_false
  intro hf
  exact hne ⟨e, he, hf⟩

theorem exists_true_of_not_all_false (S : Finset Dist) (h : ¬ ∀ e ∈ S, e.val St.b = false) :
    ∃ e ∈ S, e.val St.b = true := by
  by_contra hne
  apply h
  intro e he
  apply eq_false_of_ne_true
  intro ht
  exact hne ⟨e, he, ht⟩

/-- The marginal floor of this world: a support-novel addition raises the cost by at least 1. -/
theorem floor_holds (S : Finset Dist) (d : Dist)
    (hnov : supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S d) :
    (1 : ℝ) ≤ cost (insert d S) - cost S := by
  obtain ⟨eta, heta, h⟩ := hnov
  have h1 : 1 ≤ cost S := one_le_cost S
  by_cases hF : ∀ e ∈ S, e.val St.b = false
  · have hwinA : ((calibration () (wholeRes () pA) : NNReal) : ℝ) ≤ cost S + eta := by
      rw [bill_pA]
      linarith
    have hnoA := h pA (servesA S hF) hwinA
    have hdb : d.val St.b = true := by
      apply eq_true_of_ne_false
      intro hf
      refine hnoA ⟨maint () pA, fun _ hr => hr, ?_⟩
      show recOfB (d.val St.b) ∈ maint () pA
      rw [hf]
      exact (rfl : Rc.ra = Rc.ra)
    by_cases hT : ∀ e ∈ S, e.val St.b = true
    · exfalso
      have hwinB : ((calibration () (wholeRes () pB) : NNReal) : ℝ) ≤ cost S + eta := by
        rw [bill_pB]
        linarith
      refine h pB (servesB S hT) hwinB ⟨maint () pB, fun _ hr => hr, ?_⟩
      show recOfB (d.val St.b) ∈ maint () pB
      rw [hdb]
      exact (rfl : Rc.rb = Rc.rb)
    · obtain ⟨e, he, hef⟩ := exists_false_of_not_all_true S hT
      have h3 : 3 ≤ cost (insert d S) := three_le_cost (insert d S)
        ⟨e, Finset.mem_insert_of_mem he, hef⟩ ⟨d, Finset.mem_insert_self d S, hdb⟩
      have hc1 : cost S ≤ 1 := cost_le_one_of_allA S hF
      linarith
  · obtain ⟨e, he, het⟩ := exists_true_of_not_all_false S hF
    by_cases hT : ∀ e ∈ S, e.val St.b = true
    · have hc1 : cost S ≤ 1 := cost_le_one_of_allB S hT
      have hwinB : ((calibration () (wholeRes () pB) : NNReal) : ℝ) ≤ cost S + eta := by
        rw [bill_pB]
        linarith
      have hnoB := h pB (servesB S hT) hwinB
      have hdb : d.val St.b = false := by
        apply eq_false_of_ne_true
        intro ht
        refine hnoB ⟨maint () pB, fun _ hr => hr, ?_⟩
        show recOfB (d.val St.b) ∈ maint () pB
        rw [ht]
        exact (rfl : Rc.rb = Rc.rb)
      have h3 : 3 ≤ cost (insert d S) := three_le_cost (insert d S)
        ⟨d, Finset.mem_insert_self d S, hdb⟩ ⟨e, Finset.mem_insert_of_mem he, het⟩
      linarith
    · exfalso
      have h3 : 3 ≤ cost S := three_le_cost S (exists_false_of_not_all_true S hT) ⟨e, he, het⟩
      have hwin : ((calibration () (wholeRes () pAB) : NNReal) : ℝ) ≤ cost S + eta := by
        rw [bill_pAB]
        linarith
      exact h pAB (servesAll S) hwin ⟨maint () pAB, fun _ hr => hr, trivial⟩

/-- The held family: both distinctions. -/
noncomputable def heldD : Finset Dist := {dAd, dBd}

/-- The occupant's alignment: it sits at a and carries dA and dB. -/
noncomputable def alignP : APFB06.OriginalAlignment (K ())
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
    APFB06.heldDistinctions (K ()) (Delta ()) (hresp ()) alignP = heldD := by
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

def actualJointP : Set (Sigma fun g =>
    APFB06.OriginalAlignment (K g) (APFB06.physicalDomain (K g) (Delta g) (hresp g))) :=
  {⟨(), alignP⟩}

/-- B06 on this world, at the extensional joint class on the physical domain. -/
theorem world_B06 :
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes calibration C actualJointP := by
  have hserve : ∀ S : Finset (APFB06.Task (K ())
      (APFB06.physicalDomain (K ()) (Delta ()) (hresp ()))),
      pAB ∈ APFB06.extensionalJoint (maint ())
        (fun p s t => suff () p s (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t))
        (fun p t s => uses () p (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t) s) S :=
    fun _ _ _ => ⟨maint () pAB, fun _ hr => hr, trivial, trivial⟩
  refine ⟨⟨(), alignP⟩, Set.mem_singleton _, ?_, ?_, pAB, hserve _, St.a, trivial⟩
  · exact Finset.map_nonempty.mpr ⟨dAd, Finset.mem_insert_self _ _⟩
  · refine le_trans (sInf_le ⟨pAB, hserve _, rfl⟩) ?_
    show ((3 : NNReal) : ENNReal) ≤ ((3 : NNReal) : ENNReal)
    exact le_refl _

/-- The eight declared forms on the supplied data. -/
def EightHold : Prop :=
  APF_B01_DeclaredInput (K ())
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x))
      (fun (f : APFB01.PhysicalState (K ()) → Prop) (x : St) => f (APFB01.physicalClass (K ()) x)) ∧
    APFB02.B02SourceMeaning (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
      (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
      K Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Unit) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : Pr // p ∈ protocols g}) (R := fun _ => Pr) (Record := fun _ => Rc)
      wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Unit) (fun g => ((C g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Unit) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : Pr // p ∈ protocols g}) (R := fun _ => Pr) (Record := fun _ => Rc)
      wholeRes calibration maint suff uses (fun _ _ => True) (fun g => ((C g : NNReal) : ℝ))
      (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes calibration C actualJointP ∧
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
    refine ⟨fun x y h => by rw [cont_inj x y h], ⟨St.a, St.c, ?_⟩, pAB, Set.univ,
      fun _ _ => trivial, Set.mem_univ _, Set.mem_univ _⟩
    rcases hd with rfl | rfl <;> decide
  · rintro ⟨⟩ d
    exact lt_of_lt_of_le one_pos (one_le_cost {d})
  · intro g
    show (0 : ℝ) ≤ ((3 : NNReal) : ℝ)
    exact NNReal.coe_nonneg _
  · rintro ⟨⟩
    exact ⟨one_pos, fun S d _ _ _ hnov => floor_holds S d hnov⟩
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K ()) St.a, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-! ### The bill is not a sum over the records kept -/

instance instFintypeRc : Fintype Rc :=
  ⟨{Rc.ra, Rc.rb}, fun r => by cases r <;> simp⟩

/-- What each protocol keeps, as a finite set. -/
def kept : Pr → Finset Rc
  | .pa => {Rc.ra}
  | .pb => {Rc.rb}
  | .pab => {Rc.ra, Rc.rb}

theorem keeps_iff_mem_kept (p : Pr) (r : Rc) : keeps p r ↔ r ∈ kept p := by
  cases p <;> cases r <;> simp [keeps, kept]

/-- What a protocol maintains is the finite set it keeps. -/
theorem maint_eq_kept (p : {p : Pr // p ∈ protocols ()}) : maint () p = (↑(kept p.val) : Set Rc) := by
  ext r
  exact keeps_iff_mem_kept p.val r

/-- No assignment of costs to the records, of either sign, makes every bill the sum of the costs of the
records the protocol keeps. The pair's protocol keeps exactly the two records and bills 3; each record's
own protocol bills 1. -/
theorem no_record_costs :
    ¬ ∃ c : Rc → ℝ, ∀ p : Pr, ((calibration () p : NNReal) : ℝ) = ∑ r ∈ kept p, c r := by
  rintro ⟨c, hc⟩
  have ha : (1 : ℝ) = c Rc.ra := by
    have h := hc Pr.pa
    have h1 : ((calibration () Pr.pa : NNReal) : ℝ) = 1 := NNReal.coe_one
    rw [h1] at h
    simpa [kept] using h
  have hb : (1 : ℝ) = c Rc.rb := by
    have h := hc Pr.pb
    have h1 : ((calibration () Pr.pb : NNReal) : ℝ) = 1 := NNReal.coe_one
    rw [h1] at h
    simpa [kept] using h
  have hab : (3 : ℝ) = c Rc.ra + c Rc.rb := by
    have h := hc Pr.pab
    have h1 : ((calibration () Pr.pab : NNReal) : ℝ) = 3 := by
      show ((3 : NNReal) : ℝ) = 3
      norm_num
    rw [h1] at h
    have hne : Rc.ra ≠ Rc.rb := by decide
    rw [show kept Pr.pab = {Rc.ra, Rc.rb} from rfl, Finset.sum_pair hne] at h
    exact h
  linarith

/-! ### B02 with its second sentence -/

/-- The state holding a given side of dA and a given side of dB. -/
def stateOf : Bool → Bool → St
  | true, true => St.a
  | false, true => St.b
  | false, false => St.c
  | true, false => St.e

theorem dA_stateOf (x y : Bool) : dA (stateOf x y) = x := by cases x <;> cases y <;> rfl
theorem dB_stateOf (x y : Bool) : dB (stateOf x y) = y := by cases x <;> cases y <;> rfl

theorem every_combination_held :
    APFB02.EveryCombinationHeld (fun (d : {f : St → Bool // Delta () f}) (x : St) => d.val x) := by
  intro S v
  refine ⟨stateOf (v dAd) (v dBd), fun e _ => ?_⟩
  obtain ⟨f, hf⟩ := e
  rcases hf with rfl | rfl
  · exact dA_stateOf _ _
  · exact dB_stateOf _ _

/-- The proposed declared form of B02 at revision 2026-11-14.1 holds in this world. -/
theorem meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
      (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
      K Delta maint suff uses :=
  ⟨eight_hold.2.1, fun _ => every_combination_held⟩

/-! ### The pair is a counted family, and K1's typed conditions hold for its score -/

/-- The pair as an indexed family: dA at `false`, dB at `true`. -/
def pairD : Bool → Dist
  | false => dAd
  | true => dBd

theorem pairD_b (i : Bool) : (pairD i).val St.b = i := by cases i <;> rfl

theorem ra_needed (S : Finset Dist) (hA : ∃ d ∈ S, d.val St.b = false) :
    Rc.ra ∈ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  obtain ⟨d, hd, hdb⟩ := hA
  intro p hp
  exact keeps_ra_of_serves p S hp d hd hdb

theorem rb_needed (S : Finset Dist) (hB : ∃ d ∈ S, d.val St.b = true) :
    Rc.rb ∈ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  obtain ⟨d, hd, hdb⟩ := hB
  intro p hp
  exact keeps_rb_of_serves p S hp d hd hdb

theorem ra_not_needed (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = true) :
    Rc.ra ∉ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro h
  have h1 : keeps Pr.pb Rc.ra := h pB (servesB S hS)
  have h2 : Rc.ra = Rc.rb := h1
  cases h2

theorem rb_not_needed (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = false) :
    Rc.rb ∉ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro h
  have h1 : keeps Pr.pa Rc.rb := h pA (servesA S hS)
  have h2 : Rc.rb = Rc.ra := h1
  cases h2

theorem novel_A_over_allB (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = true) (hne : S.Nonempty) :
    supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S dAd := by
  refine ⟨1, one_pos, fun p hp hbill => ?_⟩
  rintro ⟨sigma, hsub, hsuff⟩
  obtain ⟨d, hd⟩ := hne
  have hra : keeps p.val Rc.ra := hsub hsuff
  have hrb : keeps p.val Rc.rb := keeps_rb_of_serves p S hp d hd (hS d hd)
  have h3 := bill_of_both p hra hrb
  have hc : cost S ≤ 1 := cost_le_one_of_allB S hS
  have hbill' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ cost S + 1 := hbill
  rw [h3] at hbill'
  linarith

theorem novel_B_over_allA (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = false) (hne : S.Nonempty) :
    supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S dBd := by
  refine ⟨1, one_pos, fun p hp hbill => ?_⟩
  rintro ⟨sigma, hsub, hsuff⟩
  obtain ⟨d, hd⟩ := hne
  have hrb : keeps p.val Rc.rb := hsub hsuff
  have hra : keeps p.val Rc.ra := keeps_ra_of_serves p S hp d hd (hS d hd)
  have h3 := bill_of_both p hra hrb
  have hc : cost S ≤ 1 := cost_le_one_of_allA S hS
  have hbill' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ cost S + 1 := hbill
  rw [h3] at hbill'
  linarith

theorem rest_b (i : Bool) (d : Dist) (hd : d ∈ (Finset.univ.erase i).image pairD) :
    d.val St.b = !i := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [pairD_b]
  cases i <;> cases j <;> first | rfl | exact absurd rfl hji

theorem rest_nonempty (i : Bool) : ((Finset.univ.erase i).image pairD).Nonempty :=
  ⟨pairD (!i), Finset.mem_image.mpr ⟨!i, Finset.mem_erase.mpr ⟨by cases i <;> decide,
    Finset.mem_univ _⟩, rfl⟩⟩

/-- The pair is within capacity, each member is tested and each is support-novel over the other. -/
theorem pair_counted_first_typed :
    familyAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) 3
        (Finset.univ.image pairD) ∧
      (∀ i : Bool, (fun _ : Dist => True) (pairD i)) ∧
      ∀ i : Bool, supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
        ((Finset.univ.erase i).image pairD) (pairD i) := by
  refine ⟨⟨⟨pAB, servesAll _⟩, cost_le_three _⟩, fun _ => trivial, fun i => ?_⟩
  cases i
  · exact novel_A_over_allB _ (fun d hd => rest_b false d hd) (rest_nonempty false)
  · exact novel_B_over_allA _ (fun d hd => rest_b true d hd) (rest_nonempty true)

/-- Each record that some protocol keeps has a least bill of at least 1. -/
theorem one_le_leastBill (r : Rc) (hne : ∃ p : {p : Pr // p ∈ protocols ()}, r ∈ maint () p) :
    (1 : ℝ) ≤ leastBill (wholeRes ()) (calibration ()) (maint ()) r :=
  le_leastBill (wholeRes ()) (calibration ()) (maint ()) r 1 hne (fun p _ => bill_ge_one p)

/-- The pair is a counted family with each record costing its least bill: ra is dA's own record and rb is
dB's. -/
theorem pair_is_counted_leastBill :
    SourceCounted (leastBill (wholeRes ()) (calibration ()) (maint ())) (wholeRes ())
      (calibration ()) (maint ()) (suff ()) (uses ()) (fun _ => True) 3 pairD := by
  refine ⟨pair_counted_first_typed, fun i => ?_⟩
  cases i
  · exact ⟨Rc.ra, lt_of_lt_of_le one_pos (one_le_leastBill Rc.ra ⟨pA, (rfl : Rc.ra = Rc.ra)⟩),
      ra_needed _ ⟨dAd, Finset.mem_singleton_self _, rfl⟩,
      ra_not_needed _ (fun d hd => rest_b false d hd)⟩
  · exact ⟨Rc.rb, lt_of_lt_of_le one_pos (one_le_leastBill Rc.rb ⟨pB, (rfl : Rc.rb = Rc.rb)⟩),
      rb_needed _ ⟨dBd, Finset.mem_singleton_self _, rfl⟩,
      rb_not_needed _ (fun d hd => rest_b true d hd)⟩

/-- In a world where all eight declared forms hold, B02 with its second sentence, and where no costs of
records make the bill a sum, the pair is a counted family and K1's typed conditions hold for its score,
each record costing its least bill. -/
theorem world_meets_eight_without_a_book_and_counted_pair_meets_K1 :
    EightHold ∧
      APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
        (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
        K Delta maint suff uses ∧
      (¬ ∃ c : Rc → ℝ, ∀ p : Pr, ((calibration () p : NNReal) : ℝ) = ∑ r ∈ kept p, c r) ∧
      SourceCounted (leastBill (wholeRes ()) (calibration ()) (maint ())) (wholeRes ())
        (calibration ()) (maint ()) (suff ()) (uses ()) (fun _ => True) 3 pairD ∧
      (IsBilinear (VP := Bool → ℝ) (VE := Bool → ℝ)
          (tableForm (sourcePartyScore (leastBill (wholeRes ()) (calibration ()) (maint ()))
            (maint ()) (suff ()) (uses ()) pairD)) ∧
        FaithfulNonnegDiagonal
          (tableForm (sourcePartyScore (leastBill (wholeRes ()) (calibration ()) (maint ()))
            (maint ()) (suff ()) (uses ()) pairD))
          (LinearEquiv.refl ℝ (Bool → ℝ))) :=
  ⟨eight_hold, meets_B02_r2, no_record_costs, pair_is_counted_leastBill,
    source_counted_family_meets_K1_leastBill _ _ _ _ _ _ _ _ pair_is_counted_leastBill⟩

end APFB06.OverheadWorld
