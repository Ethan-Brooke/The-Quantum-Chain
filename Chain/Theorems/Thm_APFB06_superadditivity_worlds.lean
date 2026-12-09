/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFB06_superadditivity_worlds
title: A family of supplied worlds, one for each weight of a shared record, in which the eight declared forms and both readings hold and the whole costs more than, as much as, or less than its two parts
inputs_revision: 2026-10-04.1 for the eight declared forms as encoded. Revised 2026-11-14 (v2) so that the
 worlds also meet the sentence added to B02 at revision 2026-11-14.1: see Thm_APFB06_worlds_meet_B02_r2.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the eight declared-input definition nodes, unchanged. RULING_joint_class_2026-11-13 and
 RULING_held_relation_reading_2026-11-13 (the two readings). Thm_APFB05_relation_residue (the bound these
 worlds attain). Paper 1 Supplement v9.28:5919-5930 (the shared-bus example: two bit records and a bus
 that reading either bit requires), 1779-1781 (the residue), 6481, 7313. Codebank apf/delta_calculus.py
 (Delta = epsilon * (J - R); world W1, two anchors and one irreducibly joint term) and
 apf/yang_mills_md_bridge.py, check_T_contextuality_implies_superadditive_cost (shared classical bit:
 Delta <= 0; irreducibly joint distinction: Delta > 0).
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
the worlds (APFB06.BusWorld, one for each weight w ≥ 0): eight raw states with eight different continuation
 relations, one state for each combination of sides of the three distinctions dA, dB and dR; all three are
 true at the state s0. (v1 had four states and dR true exactly where dA and dB both were. Under the new
 sentence of B02 no distinction of the domain is settled by the others, so v2 makes dR a third free
 distinction. Records, protocols, bills and every cost are unchanged.) Four records: ra for
 dA, rb for dB, rr for dR, each of weight 1, and a shared record rs of weight w that every distinction
 needs and every protocol keeps. Four protocols: one keeps ra and rs, one keeps rb and rs, one keeps ra, rb
 and rs, one keeps everything. Capacity 3 + w, floor 1. The alignment sits at s0 and carries all three.
statement: (eight_hold) all eight declared forms hold, B06 at the extensional joint class on the physical
 domain. (alignments_hold_relation) every actual joint alignment holds a relation: dR over dA and dB.
 (bill_eq_records_plus_shared) each bill is one unit for each kept record of a distinction, plus w.
 (cost_A, cost_B, cost_AB, cost_whole) the costs are 1 + w, 1 + w, 2 + w and 3 + w.
 (sharedCost_parts) dA and dB share exactly w. (residue_eq) the whole less the two parts is 1 - w, which is
 the floor less what the parts share: the bound of Thm_APFB05_relation_residue is attained.
 (whole_gt_parts_iff, whole_eq_parts_iff, whole_lt_parts_iff) the whole costs more than, as much as, or
 less than its two parts exactly as w is below, at, or above 1.
reading: with the relation held and both readings in force, the sign of the residue is not fixed by the
 eight declared forms. It is the floor of the relation less what the parts share.
not_claimed: independence from the physical inputs as the author means them; that any of these worlds is a
 physical context; that dR is "the relation between" dA and dB in any sense beyond tested and
 support-novel over the pair; anything about the hold sentence or the occupant binding.
-/
import Theorems.Thm_APFB06_held_relation_worlds
import Definitions.Def_APFPaper5_K1_SharedCost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper1.Source

namespace APFB06.BusWorld

inductive St
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7
  deriving DecidableEq

/-- The processes: for dA, for dB, for both, for both and the relation. -/
inductive Pr
  | pa | pb | pab | pabr
  deriving DecidableEq

/-- The records: one for each distinction, and the shared record rs. -/
inductive Rc
  | ra | rb | rr | rs
  deriving DecidableEq

/-- The continuation relation: eight different sets of processes. State s0 admits every process. -/
def cont : St → Pr → Prop
  | .s0, _ => True
  | .s1, q => q = Pr.pabr
  | .s2, q => q = Pr.pab ∨ q = Pr.pabr
  | .s3, _ => False
  | .s4, q => q = Pr.pa
  | .s5, q => q = Pr.pb
  | .s6, q => q = Pr.pab
  | .s7, q => q = Pr.pa ∨ q = Pr.pb

theorem cont_inj (x y : St) (h : cont x = cont y) : x = y := by
  have key : ∀ q, cont x q ↔ cont y q := fun q => by rw [h]
  have h1 := key Pr.pa
  have h2 := key Pr.pb
  have h3 := key Pr.pab
  have h4 := key Pr.pabr
  cases x <;> cases y <;> first | rfl | (exfalso; simp [cont] at h1 h2 h3 h4)

abbrev K : (g : Unit) → St → Pr → Prop := fun _ => cont

/-- True at s0, s1, s4 and s5. -/
def dA : St → Bool
  | .s0 => true
  | .s1 => true
  | .s4 => true
  | .s5 => true
  | _ => false

/-- True at s0, s2, s4 and s6. -/
def dB : St → Bool
  | .s0 => true
  | .s2 => true
  | .s4 => true
  | .s6 => true
  | _ => false

/-- The relation: true at s0, s5, s6 and s7. It takes both sides whatever sides dA and dB are held on. -/
def dR : St → Bool
  | .s0 => true
  | .s5 => true
  | .s6 => true
  | .s7 => true
  | _ => false

abbrev Delta : (g : Unit) → (St → Bool) → Prop := fun _ d => d = dA ∨ d = dB ∨ d = dR

noncomputable instance instDecEqDomain (g : Unit) : DecidableEq {d : St → Bool // Delta g d} :=
  Classical.decEq _

abbrev Dist : Type := {d : St → Bool // Delta () d}

theorem hresp (g : Unit) (d : {d : St → Bool // Delta g d}) (x y : St) (h : K g x = K g y) :
    d.val x = d.val y := by
  rw [cont_inj x y h]

def dAd : Dist := ⟨dA, Or.inl rfl⟩
def dBd : Dist := ⟨dB, Or.inr (Or.inl rfl)⟩
def dRd : Dist := ⟨dR, Or.inr (Or.inr rfl)⟩

/-- A distinction's own record, read off its values at s1 and s2. -/
def recOfB : Bool → Bool → Rc
  | true, _ => Rc.ra
  | false, true => Rc.rb
  | false, false => Rc.rr

def recOfF (f : St → Bool) : Rc := recOfB (f St.s1) (f St.s2)

abbrev recOf (d : Dist) : Rc := recOfF d.val

theorem recOf_dAd : recOf dAd = Rc.ra := rfl
theorem recOf_dBd : recOf dBd = Rc.rb := rfl
theorem recOf_dRd : recOf dRd = Rc.rr := rfl

theorem recOfB_cases (x y : Bool) :
    recOfB x y = Rc.ra ∨ recOfB x y = Rc.rb ∨ recOfB x y = Rc.rr := by
  cases x <;> cases y
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem recOf_cases (d : Dist) : recOf d = Rc.ra ∨ recOf d = Rc.rb ∨ recOf d = Rc.rr :=
  recOfB_cases _ _

theorem dRd_ne_dAd : dRd ≠ dAd := fun h => by
  have h' : Rc.rr = Rc.ra := congrArg recOf h
  cases h'

theorem dRd_ne_dBd : dRd ≠ dBd := fun h => by
  have h' : Rc.rr = Rc.rb := congrArg recOf h
  cases h'

def protocols : (g : Unit) → Set Pr := fun _ => Set.univ

def pA : {p : Pr // p ∈ protocols ()} := ⟨Pr.pa, Set.mem_univ _⟩
def pB : {p : Pr // p ∈ protocols ()} := ⟨Pr.pb, Set.mem_univ _⟩
def pAB : {p : Pr // p ∈ protocols ()} := ⟨Pr.pab, Set.mem_univ _⟩
def pABR : {p : Pr // p ∈ protocols ()} := ⟨Pr.pabr, Set.mem_univ _⟩

/-- What each protocol keeps. Every protocol keeps the shared record. -/
def keeps : Pr → Rc → Prop
  | .pa, r => r = Rc.ra ∨ r = Rc.rs
  | .pb, r => r = Rc.rb ∨ r = Rc.rs
  | .pab, r => r = Rc.ra ∨ r = Rc.rb ∨ r = Rc.rs
  | .pabr, _ => True

theorem keeps_rs (p : Pr) : keeps p Rc.rs := by
  cases p
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr (Or.inr rfl)
  · exact trivial

def maint (g : Unit) (p : {p : Pr // p ∈ protocols g}) : Set Rc := {r | keeps p.val r}

/-- A set of records is sufficient for a distinction when it holds the distinction's own record and the
shared record. -/
def suff (g : Unit) (_ : {p : Pr // p ∈ protocols g}) (s : Set Rc)
    (d : {d : St → Bool // Delta g d}) : Prop := recOfF d.val ∈ s ∧ Rc.rs ∈ s
def uses (g : Unit) (_ : {p : Pr // p ∈ protocols g}) (d : {d : St → Bool // Delta g d})
    (s : Set Rc) : Prop := recOfF d.val ∈ s ∧ Rc.rs ∈ s
def wholeRes (g : Unit) (p : {p : Pr // p ∈ protocols g}) : Pr := p.val

/-- The bills: one unit for each kept record of a distinction, plus the weight w of the shared record. -/
def calibration (w : NNReal) (_ : Unit) : Pr → NNReal
  | .pa => 1 + w
  | .pb => 1 + w
  | .pab => 2 + w
  | .pabr => 3 + w

def C (w : NNReal) : Unit → NNReal := fun _ => 3 + w

theorem serves_iff (p : {p : Pr // p ∈ protocols ()}) (d : Dist) :
    (∃ sigma : Set Rc, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma) ↔
      keeps p.val (recOf d) :=
  ⟨fun ⟨_, hs, hd, _⟩ => hs hd.1,
   fun h => ⟨maint () p, fun _ hr => hr, ⟨h, keeps_rs p.val⟩, ⟨h, keeps_rs p.val⟩⟩⟩

abbrev ServesFam (p : {p : Pr // p ∈ protocols ()}) (S : Finset Dist) : Prop :=
  ∀ d ∈ S, ∃ sigma : Set Rc, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma

theorem servesAll (S : Finset Dist) : ServesFam pABR S :=
  fun d _ => (serves_iff pABR d).mpr trivial

theorem keeps_of_serves (p : {p : Pr // p ∈ protocols ()}) (S : Finset Dist) (hp : ServesFam p S)
    (d : Dist) (hd : d ∈ S) : keeps p.val (recOf d) := (serves_iff p d).mp (hp d hd)

theorem servesA (S : Finset Dist) (h : ∀ d ∈ S, recOf d = Rc.ra) : ServesFam pA S :=
  fun d hd => (serves_iff pA d).mpr (by rw [h d hd]; exact Or.inl rfl)

theorem servesB (S : Finset Dist) (h : ∀ d ∈ S, recOf d = Rc.rb) : ServesFam pB S :=
  fun d hd => (serves_iff pB d).mpr (by rw [h d hd]; exact Or.inl rfl)

theorem servesAB (S : Finset Dist) (h : ∀ d ∈ S, recOf d ≠ Rc.rr) : ServesFam pAB S :=
  fun d hd => (serves_iff pAB d).mpr (by
    rcases recOf_cases d with h1 | h1 | h1
    · rw [h1]; exact Or.inl rfl
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · exact absurd h1 (h d hd))

section
variable (w : NNReal)

/-- The bill of a protocol, as a real number. -/
abbrev bill (p : {p : Pr // p ∈ protocols ()}) : ℝ :=
  ((calibration w () (wholeRes () p) : NNReal) : ℝ)

noncomputable abbrev cost (S : Finset Dist) : ℝ :=
  familyCost (wholeRes ()) (calibration w ()) (maint ()) (suff ()) (uses ()) S

abbrev billSet (S : Finset Dist) : Set ℝ :=
  {c : ℝ | ∃ p : {p : Pr // p ∈ protocols ()}, ServesFam p S ∧ bill w p = c}

theorem cost_eq (S : Finset Dist) : cost w S = sInf (billSet w S) := rfl

theorem bill_pA : bill w pA = 1 + (w : ℝ) := by
  show ((1 + w : NNReal) : ℝ) = 1 + (w : ℝ)
  norm_num

theorem bill_pB : bill w pB = 1 + (w : ℝ) := by
  show ((1 + w : NNReal) : ℝ) = 1 + (w : ℝ)
  norm_num

theorem bill_pAB : bill w pAB = 2 + (w : ℝ) := by
  show ((2 + w : NNReal) : ℝ) = 2 + (w : ℝ)
  norm_num

theorem bill_pABR : bill w pABR = 3 + (w : ℝ) := by
  show ((3 + w : NNReal) : ℝ) = 3 + (w : ℝ)
  norm_num

theorem one_le_bill (p : {p : Pr // p ∈ protocols ()}) : 1 + (w : ℝ) ≤ bill w p := by
  obtain ⟨q, hq⟩ := p
  cases q
  · exact le_of_eq (bill_pA w).symm
  · exact le_of_eq (bill_pB w).symm
  · show 1 + (w : ℝ) ≤ bill w pAB
    rw [bill_pAB]
    linarith
  · show 1 + (w : ℝ) ≤ bill w pABR
    rw [bill_pABR]
    linarith

/-- A protocol that keeps the relation's record is the full one. -/
theorem bill_of_rr (p : {p : Pr // p ∈ protocols ()}) (h : keeps p.val Rc.rr) :
    bill w p = 3 + (w : ℝ) := by
  obtain ⟨q, hq⟩ := p
  cases q
  · have h' : Rc.rr = Rc.ra ∨ Rc.rr = Rc.rs := h
    rcases h' with h' | h' <;> cases h'
  · have h' : Rc.rr = Rc.rb ∨ Rc.rr = Rc.rs := h
    rcases h' with h' | h' <;> cases h'
  · have h' : Rc.rr = Rc.ra ∨ Rc.rr = Rc.rb ∨ Rc.rr = Rc.rs := h
    rcases h' with h' | h' | h' <;> cases h'
  · exact bill_pABR w

/-- A protocol that keeps both ra and rb bills at least 2 + w. -/
theorem two_le_bill (p : {p : Pr // p ∈ protocols ()}) (h1 : keeps p.val Rc.ra)
    (h2 : keeps p.val Rc.rb) : 2 + (w : ℝ) ≤ bill w p := by
  obtain ⟨q, hq⟩ := p
  cases q
  · have h' : Rc.rb = Rc.ra ∨ Rc.rb = Rc.rs := h2
    rcases h' with h' | h' <;> cases h'
  · have h' : Rc.ra = Rc.rb ∨ Rc.ra = Rc.rs := h1
    rcases h' with h' | h' <;> cases h'
  · exact le_of_eq (bill_pAB w).symm
  · show 2 + (w : ℝ) ≤ bill w pABR
    rw [bill_pABR]
    linarith

theorem billSet_nonempty (S : Finset Dist) : (billSet w S).Nonempty := ⟨_, pABR, servesAll S, rfl⟩

theorem billSet_bdd (S : Finset Dist) : BddBelow (billSet w S) :=
  ⟨0, by rintro c ⟨p, _, rfl⟩; exact NNReal.coe_nonneg _⟩

theorem one_le_cost (S : Finset Dist) : 1 + (w : ℝ) ≤ cost w S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty w S) ?_
  rintro c ⟨p, _, rfl⟩
  exact one_le_bill w p

theorem cost_le_three (S : Finset Dist) : cost w S ≤ 3 + (w : ℝ) := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd w S) ⟨pABR, servesAll S, bill_pABR w⟩

theorem cost_le_two (S : Finset Dist) (h : ∀ d ∈ S, recOf d ≠ Rc.rr) : cost w S ≤ 2 + (w : ℝ) := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd w S) ⟨pAB, servesAB S h, bill_pAB w⟩

theorem cost_le_one_of_allA (S : Finset Dist) (h : ∀ d ∈ S, recOf d = Rc.ra) :
    cost w S ≤ 1 + (w : ℝ) := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd w S) ⟨pA, servesA S h, bill_pA w⟩

theorem cost_le_one_of_allB (S : Finset Dist) (h : ∀ d ∈ S, recOf d = Rc.rb) :
    cost w S ≤ 1 + (w : ℝ) := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd w S) ⟨pB, servesB S h, bill_pB w⟩

theorem three_le_cost (S : Finset Dist) (hR : ∃ e ∈ S, recOf e = Rc.rr) :
    3 + (w : ℝ) ≤ cost w S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty w S) ?_
  rintro c ⟨p, hp, rfl⟩
  obtain ⟨e, he, hk⟩ := hR
  have h := keeps_of_serves p S hp e he
  rw [hk] at h
  exact le_of_eq (bill_of_rr w p h).symm

theorem two_le_cost (S : Finset Dist) (hA : ∃ e ∈ S, recOf e = Rc.ra)
    (hB : ∃ e ∈ S, recOf e = Rc.rb) : 2 + (w : ℝ) ≤ cost w S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty w S) ?_
  rintro c ⟨p, hp, rfl⟩
  obtain ⟨e, he, hk⟩ := hA
  obtain ⟨f, hf, hkf⟩ := hB
  have h1 := keeps_of_serves p S hp e he
  rw [hk] at h1
  have h2 := keeps_of_serves p S hp f hf
  rw [hkf] at h2
  exact two_le_bill w p h1 h2

/-- The marginal floor of these worlds: a support-novel addition raises the cost by at least 1. -/
theorem floor_holds (S : Finset Dist) (d : Dist)
    (hnov : supportNovel (wholeRes ()) (calibration w ()) (maint ()) (suff ()) (uses ()) S d) :
    (1 : ℝ) ≤ cost w (insert d S) - cost w S := by
  obtain ⟨eta, heta, h⟩ := hnov
  have h1 := one_le_cost w S
  have key : ∀ p : {p : Pr // p ∈ protocols ()}, ServesFam p S → bill w p ≤ cost w S + eta →
      ¬ keeps p.val (recOf d) := fun p hp hwin hk =>
    h p hp hwin ⟨maint () p, fun _ hr => hr, hk, keeps_rs p.val⟩
  by_cases hR : ∃ e ∈ S, recOf e = Rc.rr
  · exfalso
    have h3 := three_le_cost w S hR
    exact key pABR (servesAll S) (by rw [bill_pABR]; linarith) trivial
  · have hnoR : ∀ e ∈ S, recOf e ≠ Rc.rr := fun e he hk => hR ⟨e, he, hk⟩
    by_cases hA : ∃ e ∈ S, recOf e = Rc.ra
    · by_cases hB : ∃ e ∈ S, recOf e = Rc.rb
      · have hc : cost w S ≤ 2 + (w : ℝ) := cost_le_two w S hnoR
        have h2 := two_le_cost w S hA hB
        have hnk := key pAB (servesAB S hnoR) (by rw [bill_pAB]; linarith)
        have hd : recOf d = Rc.rr := by
          rcases recOf_cases d with hk | hk | hk
          · exact absurd (show keeps pAB.val (recOf d) by rw [hk]; exact Or.inl rfl) hnk
          · exact absurd (show keeps pAB.val (recOf d) by rw [hk]; exact Or.inr (Or.inl rfl)) hnk
          · exact hk
        have h3 := three_le_cost w (insert d S) ⟨d, Finset.mem_insert_self d S, hd⟩
        linarith
      · have hallA : ∀ e ∈ S, recOf e = Rc.ra := fun e he => by
          rcases recOf_cases e with hk | hk | hk
          · exact hk
          · exact absurd ⟨e, he, hk⟩ hB
          · exact absurd hk (hnoR e he)
        have hc : cost w S ≤ 1 + (w : ℝ) := cost_le_one_of_allA w S hallA
        have hnk := key pA (servesA S hallA) (by rw [bill_pA]; linarith)
        obtain ⟨e, he, hek⟩ := hA
        rcases recOf_cases d with hk | hk | hk
        · exact absurd (show keeps pA.val (recOf d) by rw [hk]; exact Or.inl rfl) hnk
        · have h2 := two_le_cost w (insert d S) ⟨e, Finset.mem_insert_of_mem he, hek⟩
            ⟨d, Finset.mem_insert_self d S, hk⟩
          linarith
        · have h3 := three_le_cost w (insert d S) ⟨d, Finset.mem_insert_self d S, hk⟩
          linarith
    · by_cases hB : ∃ e ∈ S, recOf e = Rc.rb
      · have hallB : ∀ e ∈ S, recOf e = Rc.rb := fun e he => by
          rcases recOf_cases e with hk | hk | hk
          · exact absurd ⟨e, he, hk⟩ hA
          · exact hk
          · exact absurd hk (hnoR e he)
        have hc : cost w S ≤ 1 + (w : ℝ) := cost_le_one_of_allB w S hallB
        have hnk := key pB (servesB S hallB) (by rw [bill_pB]; linarith)
        obtain ⟨e, he, hek⟩ := hB
        rcases recOf_cases d with hk | hk | hk
        · have h2 := two_le_cost w (insert d S) ⟨d, Finset.mem_insert_self d S, hk⟩
            ⟨e, Finset.mem_insert_of_mem he, hek⟩
          linarith
        · exact absurd (show keeps pB.val (recOf d) by rw [hk]; exact Or.inl rfl) hnk
        · have h3 := three_le_cost w (insert d S) ⟨d, Finset.mem_insert_self d S, hk⟩
          linarith
      · have hnone : ∀ e ∈ S, False := fun e he => by
          rcases recOf_cases e with hk | hk | hk
          · exact hA ⟨e, he, hk⟩
          · exact hB ⟨e, he, hk⟩
          · exact hnoR e he hk
        have hc : cost w S ≤ 1 + (w : ℝ) :=
          cost_le_one_of_allA w S (fun e he => (hnone e he).elim)
        have hnkA := key pA (fun e he => (hnone e he).elim) (by rw [bill_pA]; linarith)
        have hnkB := key pB (fun e he => (hnone e he).elim) (by rw [bill_pB]; linarith)
        rcases recOf_cases d with hk | hk | hk
        · exact absurd (show keeps pA.val (recOf d) by rw [hk]; exact Or.inl rfl) hnkA
        · exact absurd (show keeps pB.val (recOf d) by rw [hk]; exact Or.inl rfl) hnkB
        · have h3 := three_le_cost w (insert d S) ⟨d, Finset.mem_insert_self d S, hk⟩
          linarith

end

/-- The held family: dA, dB and the relation. -/
noncomputable def heldD : Finset Dist := {dAd, dBd, dRd}

/-- The occupant's alignment: it sits at s0 and carries all three. -/
noncomputable def alignP : APFB06.OriginalAlignment (K ())
    (APFB06.physicalDomain (K ()) (Delta ()) (hresp ())) where
  carrier := APFB01.physicalClass (K ()) St.s0
  carried := heldD.map (APFB06.taskEquiv (K ()) (Delta ()) (hresp ())).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · rfl
    · rcases Finset.mem_insert.mp hd' with rfl | hd''
      · rfl
      · rw [Finset.mem_singleton.mp hd'']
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

section
variable (w : NNReal)

/-- B06 on these worlds, at the extensional joint class on the physical domain. -/
theorem world_B06 :
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes (calibration w) (C w) actualJointP := by
  have hserve : ∀ S : Finset (APFB06.Task (K ())
      (APFB06.physicalDomain (K ()) (Delta ()) (hresp ()))),
      pABR ∈ APFB06.extensionalJoint (maint ())
        (fun p s t => suff () p s (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t))
        (fun p t s => uses () p (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t) s) S :=
    fun _ _ _ => ⟨maint () pABR, fun _ hr => hr, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  refine ⟨⟨(), alignP⟩, Set.mem_singleton _, ?_, ?_, pABR, hserve _, St.s0, trivial⟩
  · exact Finset.map_nonempty.mpr ⟨dAd, Finset.mem_insert_self _ _⟩
  · refine le_trans (sInf_le ⟨pABR, hserve _, rfl⟩) ?_
    show ((3 + w : NNReal) : ENNReal) ≤ ((3 + w : NNReal) : ENNReal)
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
      wholeRes (calibration w) maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Unit) (fun g => ((C w g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Unit) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : Pr // p ∈ protocols g}) (R := fun _ => Pr) (Record := fun _ => Rc)
      wholeRes (calibration w) maint suff uses (fun _ _ => True) (fun g => ((C w g : NNReal) : ℝ))
      (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes (calibration w) (C w) actualJointP ∧
    APFB07a.A2Selection (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K ()))
      (fun _ s => s = APFB01.physicalClass (K ()) St.s0) (fun _ _ => (1 : ℝ))
      (fun _ => APFB01.physicalClass (K ()) St.s0) ∧
    APFB07b.BWUniqueMinimum (Interface := Unit)
      (Configuration := fun _ => APFB01.PhysicalState (K ()))
      (fun _ s => s = APFB01.physicalClass (K ()) St.s0) (fun _ _ => (1 : ℝ))

/-- All eight declared forms hold on the supplied data, for every weight of the shared record. -/
theorem eight_hold : EightHold w := by
  have hdesc : ∀ f : APFB01.PhysicalState (K ()) → Prop,
      APFB01.Descends (K ()) (fun x : St => f (APFB01.physicalClass (K ()) x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  have hw : (0 : ℝ) ≤ (w : ℝ) := NNReal.coe_nonneg w
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, world_B06 w, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨fun x y h => by rw [cont_inj x y h], ⟨St.s0, St.s3, ?_⟩, pABR, Set.univ,
      fun _ _ => trivial, ⟨Set.mem_univ _, Set.mem_univ _⟩, ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
    rcases hd with rfl | rfl | rfl <;> decide
  · rintro ⟨⟩ d
    have h := one_le_cost w {d}
    show (0 : ℝ) < cost w {d}
    linarith
  · intro g
    show (0 : ℝ) ≤ ((3 + w : NNReal) : ℝ)
    exact NNReal.coe_nonneg _
  · rintro ⟨⟩
    exact ⟨one_pos, fun S d _ _ _ hnov => floor_holds w S d hnov⟩
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K ()) St.s0, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-- The occupant's alignment holds a relation: dR is tested and needs a record that the pair dA, dB
does not need. -/
theorem alignment_holds_relation :
    APFB06.AlignmentHoldsRelation (K ()) (Delta ()) (hresp ()) (wholeRes ()) (calibration w ())
      (maint ()) (suff ()) (uses ()) (fun _ => True) alignP := by
  refine ⟨{dAd, dBd}, dRd, ⟨dAd, Finset.mem_insert_self _ _⟩, ?_, ?_, trivial, ?_⟩
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact dRd_ne_dAd h
    · exact dRd_ne_dBd (Finset.mem_singleton.mp h)
  · intro d hd
    rw [held_eq]
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton_self _))))
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp h]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))
  · refine ⟨1 / 2, by norm_num, fun p hp hwin => ?_⟩
    rintro ⟨s, hs, hd⟩
    have hk : keeps p.val Rc.rr := hs hd.1
    have hb := bill_of_rr w p hk
    have hc : cost w {dAd, dBd} ≤ 2 + (w : ℝ) := cost_le_two w _ (fun e he => by
      rcases Finset.mem_insert.mp he with rfl | he
      · rw [recOf_dAd]
        exact fun h => by cases h
      · rw [Finset.mem_singleton.mp he, recOf_dBd]
        exact fun h => by cases h)
    have hwin' : bill w p ≤ cost w {dAd, dBd} + 1 / 2 := hwin
    rw [hb] at hwin'
    linarith

/-- The reading of 2026-11-13 holds here: every actual joint alignment holds a relation. -/
theorem alignments_hold_relation :
    ∀ o : Sigma fun g => APFB06.OriginalAlignment (K g)
        (APFB06.physicalDomain (K g) (Delta g) (hresp g)),
      o ∈ actualJointP →
      APFB06.AlignmentHoldsRelation (K o.1) (Delta o.1) (hresp o.1) (wholeRes o.1)
        (calibration w o.1) (maint o.1) (suff o.1) (uses o.1) (fun _ => True) o.2 := by
  intro o ho
  have ho' : o = ⟨(), alignP⟩ := ho
  subst ho'
  exact alignment_holds_relation w

theorem cost_A : cost w {dAd} = 1 + (w : ℝ) :=
  le_antisymm
    (cost_le_one_of_allA w {dAd} (fun e he => by rw [Finset.mem_singleton.mp he]; exact recOf_dAd))
    (one_le_cost w _)

theorem cost_B : cost w {dBd} = 1 + (w : ℝ) :=
  le_antisymm
    (cost_le_one_of_allB w {dBd} (fun e he => by rw [Finset.mem_singleton.mp he]; exact recOf_dBd))
    (one_le_cost w _)

theorem cost_AB : cost w ({dAd} ∪ {dBd}) = 2 + (w : ℝ) :=
  le_antisymm
    (cost_le_two w _ (fun e he => by
      rcases Finset.mem_union.mp he with he | he
      · rw [Finset.mem_singleton.mp he, recOf_dAd]
        exact fun h => by cases h
      · rw [Finset.mem_singleton.mp he, recOf_dBd]
        exact fun h => by cases h))
    (two_le_cost w _
      ⟨dAd, Finset.mem_union_left _ (Finset.mem_singleton_self _), recOf_dAd⟩
      ⟨dBd, Finset.mem_union_right _ (Finset.mem_singleton_self _), recOf_dBd⟩)

theorem cost_whole : cost w (insert dRd ({dAd} ∪ {dBd})) = 3 + (w : ℝ) :=
  le_antisymm (cost_le_three w _)
    (three_le_cost w _ ⟨dRd, Finset.mem_insert_self _ _, recOf_dRd⟩)

/-- The two parts share exactly the shared record's weight. -/
theorem sharedCost_parts : APFPaper5.K1.sharedCost (cost w) {dAd} {dBd} = (w : ℝ) := by
  unfold APFPaper5.K1.sharedCost
  rw [cost_AB, cost_A, cost_B]
  ring

/-- The whole less its two parts is the floor less what the parts share. -/
theorem residue_eq :
    cost w (insert dRd ({dAd} ∪ {dBd})) - cost w {dAd} - cost w {dBd} =
      1 - APFPaper5.K1.sharedCost (cost w) {dAd} {dBd} := by
  rw [sharedCost_parts, cost_whole, cost_A, cost_B]
  ring

theorem whole_gt_parts_iff :
    cost w {dAd} + cost w {dBd} < cost w (insert dRd ({dAd} ∪ {dBd})) ↔ (w : ℝ) < 1 := by
  rw [cost_whole, cost_A, cost_B]
  constructor <;> intro h <;> linarith

theorem whole_eq_parts_iff :
    cost w (insert dRd ({dAd} ∪ {dBd})) = cost w {dAd} + cost w {dBd} ↔ (w : ℝ) = 1 := by
  rw [cost_whole, cost_A, cost_B]
  constructor <;> intro h <;> linarith

theorem whole_lt_parts_iff :
    cost w (insert dRd ({dAd} ∪ {dBd})) < cost w {dAd} + cost w {dBd} ↔ 1 < (w : ℝ) := by
  rw [cost_whole, cost_A, cost_B]
  constructor <;> intro h <;> linarith

end

/-- The records of distinctions each protocol keeps (the shared record aside). -/
def keptOwn : Pr → Finset Rc
  | .pa => {Rc.ra}
  | .pb => {Rc.rb}
  | .pab => {Rc.ra, Rc.rb}
  | .pabr => {Rc.ra, Rc.rb, Rc.rr}

/-- Each bill is one unit for each kept record of a distinction, plus the shared record's weight. -/
theorem bill_eq_records_plus_shared (w : NNReal) (p : Pr) :
    calibration w () p = ((keptOwn p).card : NNReal) + w := by
  cases p
  · show (1 + w : NNReal) = ((({Rc.ra} : Finset Rc).card : ℕ) : NNReal) + w
    simp
  · show (1 + w : NNReal) = ((({Rc.rb} : Finset Rc).card : ℕ) : NNReal) + w
    simp
  · have hc : ({Rc.ra, Rc.rb} : Finset Rc).card = 2 := by decide
    show (2 + w : NNReal) = ((({Rc.ra, Rc.rb} : Finset Rc).card : ℕ) : NNReal) + w
    rw [hc]
    norm_num
  · have hc : ({Rc.ra, Rc.rb, Rc.rr} : Finset Rc).card = 3 := by decide
    show (3 + w : NNReal) = ((({Rc.ra, Rc.rb, Rc.rr} : Finset Rc).card : ℕ) : NNReal) + w
    rw [hc]
    norm_num

end APFB06.BusWorld
