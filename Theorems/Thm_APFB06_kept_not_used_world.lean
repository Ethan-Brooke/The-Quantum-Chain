/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-16; not
 gated, not reviewed, not released, not bundled, not built in the ledger repo, not built on the build
 machine)
name: APFB06_kept_not_used_world
title: A world that meets the eight declared forms, the occupant statement in full and the sentence on sufficiency, in which each member of a pair has a paid record of its own and K1's typed conditions hold for the pair's score, yet one member is not support-novel over the other: the other's protocol keeps a record sufficient for it and does not use it for it
inputs_revision: 2026-11-14.1 (the occupant statement and the sentence on sufficiency are NOT installed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-16 15:09 HST: "5-12 as advised", call 12B of TEE_UP_open_decisions_2026-11-16:
 "does a record of one's own give support novelty? Derive or build a world."
 CONSULTED FIRST. Paper 1 Supplement v9.28: 1824 ("add a derived discriminator reading a digit of an
 already-maintained record ... and the increment vanishes": the shared-record regime, where novelty
 fails); 2625 (the support assignment of a protocol is what the protocol USES to realize d; support
 novelty is said of records a protocol MAINTAINS that are sufficient to realize d); 2526-2530 (charged
 carriage, a clause of support-independent resolution and not of the eight). Codebank:
 apf/kappa_int_bounds.py (support-novel and support-independent are "physical hypotheses not certified").
 Existing Lean: Thm_APFPaper1_supportNovel_of_private_record (this seat, 2026-11-14: on a record ledger
 with OWN RECORDS in the strong form, a private record gives support novelty);
 Thm_APFPaper5_K1_support_novel_of_own_record (this pass: the same from the occupant statement and
 KeptSufficientServes). This file is built on the twins world's frame: its states, processes, bills and
 continuation relation are the same; what protocols keep, and what is sufficient, are new.
the world: two records. The protocol for dA keeps a1. The protocol for dB keeps b1. The pair's protocol
 keeps both. A set of records is sufficient for dB when it holds b1, and for dA when it holds a1 or b1,
 whichever protocol keeps it. The protocol for dB realizes dB only: it keeps b1, which is sufficient for
 dA, and does not use it for dA. Bills are 0, 1, 1, 2: every protocol's bill is the number of records it
 keeps.
consumes_inputs: none (a supplied world).
theorems:
 - (eight_hold, meets_B02_r2) the eight declared forms and B02 with its second sentence hold; the floor
   of B05 is 1.
 - (meets_in_full, sufficiencyCarries) the occupant statement holds in full for every family, each record
   at 1, and sufficiency is the records' own.
 - (pair_has_own_paid_record, pair_meets_K1) each member has a record of its own at cost 1, and K1's
   typed conditions hold for the pair's score.
 - (dA_not_novel_over_allB, pair_not_first_typed) dA is not support-novel over dB, so the pair is not
   counted as first typed, though it is within capacity and tested. (novel_B_over_allA) dB is
   support-novel over dA.
 - (kept_not_used, not_keptSufficientServes) the protocol for dB keeps a record sufficient for dA and
   does not serve dA.
what it shows: on the forms as typed, a record of one's own does NOT give support novelty, even with the
 occupant statement in full and the sentence on sufficiency. What fails here is KeptSufficientServes,
 and with it the general theorem applies.
not claimed:
 - Anything about the physical data. This is a supplied world, a countermodel.
 - That a protocol may physically keep a record sufficient for a distinction without realizing it. The
   declared forms allow it; whether the Supplement does is not ruled.
 - That Paper 5's obligation K1 is discharged. Anything about orientation, a hold, a turn or K3.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
   is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Theorems.Thm_APFPaper5_K1_support_novel_of_own_record
import Theorems.Thm_APFB06_worlds_against_the_occupant_statement
import Theorems.Thm_APFPaper5_K1_counted_pair_under_the_occupant_statement
import Theorems.Thm_APFPaper5_K1_table_kernel_and_support
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Source APFPaper5.K1

namespace APFB06.KeptNotUsedWorld

inductive St
  | a | b | c | e
  deriving DecidableEq

/-- The processes: do nothing, the protocol for dA, the protocol for dB, the protocol for both. -/
inductive Pr
  | p0 | pa | pb | pab
  deriving DecidableEq

/-- The records: a1, which the protocol for dA keeps, and b1, which the protocol for dB keeps. -/
inductive Rc
  | a1 | b1
  deriving DecidableEq

instance instFintypeRc : Fintype Rc :=
  ⟨{Rc.a1, Rc.b1}, fun x => by cases x <;> simp⟩

/-- The continuation relation. Every state admits doing nothing. Beyond that: state a admits every
process, state b the pair's process, state c nothing more, state e the process for dA. -/
def cont : St → Pr → Prop
  | .a, _ => True
  | .b, q => q = Pr.pab ∨ q = Pr.p0
  | .c, q => q = Pr.p0
  | .e, q => q = Pr.pa ∨ q = Pr.p0

theorem cont_inj (x y : St) (h : cont x = cont y) : x = y := by
  have hab : cont St.a ≠ cont St.b := fun h => by
    have h' : Pr.pa = Pr.pab ∨ Pr.pa = Pr.p0 := Eq.mp (congrFun h Pr.pa) trivial
    rcases h' with h' | h' <;> cases h'
  have hac : cont St.a ≠ cont St.c := fun h => by
    have h' : Pr.pa = Pr.p0 := Eq.mp (congrFun h Pr.pa) trivial
    cases h'
  have hbc : cont St.b ≠ cont St.c := fun h => by
    have h' : Pr.pab = Pr.p0 :=
      Eq.mp (congrFun h Pr.pab) (show Pr.pab = Pr.pab ∨ Pr.pab = Pr.p0 from Or.inl rfl)
    cases h'
  have hae : cont St.a ≠ cont St.e := fun h => by
    have h' : Pr.pab = Pr.pa ∨ Pr.pab = Pr.p0 := Eq.mp (congrFun h Pr.pab) trivial
    rcases h' with h' | h' <;> cases h'
  have hbe : cont St.b ≠ cont St.e := fun h => by
    have h' : Pr.pab = Pr.pa ∨ Pr.pab = Pr.p0 :=
      Eq.mp (congrFun h Pr.pab) (show Pr.pab = Pr.pab ∨ Pr.pab = Pr.p0 from Or.inl rfl)
    rcases h' with h' | h' <;> cases h'
  have hce : cont St.c ≠ cont St.e := fun h => by
    have h' : Pr.pa = Pr.p0 :=
      Eq.mpr (congrFun h Pr.pa) (show Pr.pa = Pr.pa ∨ Pr.pa = Pr.p0 from Or.inl rfl)
    cases h'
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

abbrev Delta : (g : Unit) → (St → Bool) → Prop := fun _ d => d = dA ∨ d = dB

noncomputable instance instDecEqDomain (g : Unit) : DecidableEq {d : St → Bool // Delta g d} :=
  Classical.decEq _

abbrev Dist : Type := {d : St → Bool // Delta () d}

theorem hresp (g : Unit) (d : {d : St → Bool // Delta g d}) (x y : St) (h : K g x = K g y) :
    d.val x = d.val y := by
  rw [cont_inj x y h]

def dAd : Dist := ⟨dA, Or.inl rfl⟩
def dBd : Dist := ⟨dB, Or.inr rfl⟩

theorem dAd_b : dAd.val St.b = false := rfl
theorem dBd_b : dBd.val St.b = true := rfl

theorem dBd_ne_dAd : dBd ≠ dAd := fun h =>
  Bool.noConfusion (show true = false from congrArg (fun d : Dist => d.val St.b) h)

/-- The protocols: all four processes. -/
def protocols : (g : Unit) → Set Pr := fun _ => Set.univ

def pZ : {p : Pr // p ∈ protocols ()} := ⟨Pr.p0, Set.mem_univ _⟩
def pA : {p : Pr // p ∈ protocols ()} := ⟨Pr.pa, Set.mem_univ _⟩
def pB : {p : Pr // p ∈ protocols ()} := ⟨Pr.pb, Set.mem_univ _⟩
def pAB : {p : Pr // p ∈ protocols ()} := ⟨Pr.pab, Set.mem_univ _⟩

/-- What each protocol keeps. The pair's protocol keeps both records. -/
def keeps : Pr → Rc → Prop
  | .p0, _ => False
  | .pa, r => r = Rc.a1
  | .pb, r => r = Rc.b1
  | .pab, _ => True

/-- Which distinctions a process realizes, read off the distinction's value at b: false for dA, true for
dB. -/
def realizes : Pr → Bool → Prop
  | .p0, _ => False
  | .pa, v => v = false
  | .pb, v => v = true
  | .pab, _ => True

def maint (g : Unit) (p : {p : Pr // p ∈ protocols g}) : Set Rc := {x | keeps p.val x}

/-- Whether a set of records is sufficient, by the distinction's value at b (false for dA, true for dB):
b1 is sufficient for either, and a1 is sufficient for dA. -/
def suffR (s : Set Rc) (v : Bool) : Prop :=
  Rc.b1 ∈ s ∨ (v = false ∧ Rc.a1 ∈ s)

/-- In a protocol, a set of records is sufficient for a distinction when the records say so. The protocol
is not consulted. -/
def suff (g : Unit) (_ : {p : Pr // p ∈ protocols g}) (s : Set Rc)
    (d : {d : St → Bool // Delta g d}) : Prop := suffR s (d.val St.b)
def uses (g : Unit) (p : {p : Pr // p ∈ protocols g}) (d : {d : St → Bool // Delta g d})
    (s : Set Rc) : Prop := realizes p.val (d.val St.b) ∧ maint g p ⊆ s
def wholeRes (g : Unit) (p : {p : Pr // p ∈ protocols g}) : Pr := p.val
def calibration (_ : Unit) : Pr → NNReal
  | .p0 => 0
  | .pa => 1
  | .pb => 1
  | .pab => 2
def C : Unit → NNReal := fun _ => 2


/-- A protocol that realizes a distinction keeps records sufficient for it. -/
theorem suff_of_realizes (p : {p : Pr // p ∈ protocols ()}) (v : Bool) (h : realizes p.val v) :
    suffR (maint () p) v := by
  obtain ⟨q, hq⟩ := p
  cases q
  · exact False.elim h
  · have hv : v = false := h
    exact Or.inr ⟨hv, (rfl : Rc.a1 = Rc.a1)⟩
  · exact Or.inl (rfl : Rc.b1 = Rc.b1)
  · exact Or.inl trivial

theorem serves_iff (p : {p : Pr // p ∈ protocols ()}) (d : Dist) :
    (∃ sigma : Set Rc, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma) ↔
      realizes p.val (d.val St.b) :=
  ⟨fun ⟨_, _, _, hu⟩ => hu.1,
    fun h => ⟨maint () p, fun _ hr => hr, suff_of_realizes p _ h, ⟨h, fun _ hr => hr⟩⟩⟩

/-- The pair's protocol keeps records sufficient for every distinction. -/
theorem suff_pAB (d : Dist) : suff () pAB (maint () pAB) d := suff_of_realizes pAB _ trivial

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

/-! ### Bills -/

theorem bill_pZ : ((calibration () (wholeRes () pZ) : NNReal) : ℝ) = 0 := by
  show ((0 : NNReal) : ℝ) = 0
  exact NNReal.coe_zero

theorem bill_pA : ((calibration () (wholeRes () pA) : NNReal) : ℝ) = 1 := by
  show ((1 : NNReal) : ℝ) = 1
  exact NNReal.coe_one

theorem bill_pB : ((calibration () (wholeRes () pB) : NNReal) : ℝ) = 1 := by
  show ((1 : NNReal) : ℝ) = 1
  exact NNReal.coe_one

theorem bill_pAB : ((calibration () (wholeRes () pAB) : NNReal) : ℝ) = 2 := by
  show ((2 : NNReal) : ℝ) = 2
  norm_num

/-- A protocol that realizes a distinction bills at least 1. -/
theorem bill_ge_one_of_realizes (p : {p : Pr // p ∈ protocols ()}) (v : Bool)
    (h : realizes p.val v) : (1 : ℝ) ≤ ((calibration () (wholeRes () p) : NNReal) : ℝ) := by
  obtain ⟨q, hq⟩ := p
  cases q
  · exact False.elim h
  · exact le_of_eq bill_pA.symm
  · exact le_of_eq bill_pB.symm
  · have h2 : ((calibration () (wholeRes () (⟨Pr.pab, hq⟩ : {p : Pr // p ∈ protocols ()})) : NNReal) : ℝ)
        = 2 := bill_pAB
    rw [h2]
    norm_num

/-- A process that realizes both distinctions is the pair's. -/
theorem eq_pab_of_both (q : Pr) (h1 : realizes q false) (h2 : realizes q true) : q = Pr.pab := by
  cases q
  · exact False.elim h1
  · have h2' : true = false := h2
    cases h2'
  · have h1' : false = true := h1
    cases h1'
  · rfl

/-- A protocol that realizes both distinctions bills 2. -/
theorem bill_of_both (p : {p : Pr // p ∈ protocols ()}) (h1 : realizes p.val false)
    (h2 : realizes p.val true) : ((calibration () (wholeRes () p) : NNReal) : ℝ) = 2 := by
  obtain ⟨q, hq⟩ := p
  have hq' : q = Pr.pab := eq_pab_of_both q h1 h2
  subst hq'
  exact bill_pAB

/-- A protocol that bills nothing is the do-nothing one. -/
theorem eq_pZ_of_bill_le_zero (p : {p : Pr // p ∈ protocols ()})
    (h : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ 0) : p = pZ := by
  obtain ⟨q, hq⟩ := p
  cases q
  · rfl
  · have h1 : ((calibration () (wholeRes () (⟨Pr.pa, hq⟩ : {p : Pr // p ∈ protocols ()})) : NNReal) : ℝ)
        = 1 := bill_pA
    rw [h1] at h
    norm_num at h
  · have h1 : ((calibration () (wholeRes () (⟨Pr.pb, hq⟩ : {p : Pr // p ∈ protocols ()})) : NNReal) : ℝ)
        = 1 := bill_pB
    rw [h1] at h
    norm_num at h
  · have h2 : ((calibration () (wholeRes () (⟨Pr.pab, hq⟩ : {p : Pr // p ∈ protocols ()})) : NNReal) : ℝ)
        = 2 := bill_pAB
    rw [h2] at h
    norm_num at h

/-! ### Family costs -/

theorem billSet_nonempty (S : Finset Dist) : (billSet S).Nonempty := ⟨_, pAB, servesAll S, rfl⟩

theorem billSet_bdd (S : Finset Dist) : BddBelow (billSet S) :=
  ⟨0, by rintro c ⟨p, _, rfl⟩; exact NNReal.coe_nonneg _⟩

theorem realizes_of_serves (p : {p : Pr // p ∈ protocols ()}) (S : Finset Dist) (hp : ServesFam p S)
    (d : Dist) (hd : d ∈ S) : realizes p.val (d.val St.b) :=
  (serves_iff p d).mp (hp d hd)

theorem one_le_cost_of_nonempty (S : Finset Dist) (hne : S.Nonempty) : 1 ≤ cost S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty S) ?_
  rintro c ⟨p, hp, rfl⟩
  obtain ⟨d, hd⟩ := hne
  exact bill_ge_one_of_realizes p _ (realizes_of_serves p S hp d hd)

theorem cost_le_two (S : Finset Dist) : cost S ≤ 2 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pAB, servesAll S, bill_pAB⟩

theorem servesA (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = false) : ServesFam pA S :=
  fun d hd => (serves_iff pA d).mpr (by rw [h d hd]; exact (rfl : false = false))

theorem servesB (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = true) : ServesFam pB S :=
  fun d hd => (serves_iff pB d).mpr (by rw [h d hd]; exact (rfl : true = true))

theorem cost_le_one_of_allA (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = false) : cost S ≤ 1 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pA, servesA S h, bill_pA⟩

theorem cost_le_one_of_allB (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = true) : cost S ≤ 1 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pB, servesB S h, bill_pB⟩

theorem realizes_false_of_serves (p : {p : Pr // p ∈ protocols ()}) (S : Finset Dist)
    (hp : ServesFam p S) (hA : ∃ d ∈ S, d.val St.b = false) : realizes p.val false := by
  obtain ⟨d, hd, hdb⟩ := hA
  have h := realizes_of_serves p S hp d hd
  rw [hdb] at h
  exact h

theorem realizes_true_of_serves (p : {p : Pr // p ∈ protocols ()}) (S : Finset Dist)
    (hp : ServesFam p S) (hB : ∃ d ∈ S, d.val St.b = true) : realizes p.val true := by
  obtain ⟨d, hd, hdb⟩ := hB
  have h := realizes_of_serves p S hp d hd
  rw [hdb] at h
  exact h

theorem two_le_cost (S : Finset Dist) (hA : ∃ d ∈ S, d.val St.b = false)
    (hB : ∃ d ∈ S, d.val St.b = true) : 2 ≤ cost S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty S) ?_
  rintro c ⟨p, hp, rfl⟩
  exact le_of_eq (bill_of_both p (realizes_false_of_serves p S hp hA)
    (realizes_true_of_serves p S hp hB)).symm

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

/-! ### Holding nothing costs nothing -/

theorem maint_pZ : maint () pZ = ∅ := by
  ext x
  constructor
  · intro h
    exact False.elim h
  · intro h
    exact False.elim h

theorem holdingNothingFree : HoldingNothingFree (wholeRes ()) (calibration ()) (maint ()) :=
  ⟨pZ, maint_pZ, bill_pZ⟩

theorem cost_empty : cost ∅ = 0 :=
  familyCost_empty_eq_zero (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
    holdingNothingFree

/-- The protocol for dB keeps b1, and b1 is sufficient for every distinction. -/
theorem b1_suffices_in_pB (d : Dist) : suff () pB (maint () pB) d :=
  Or.inl (rfl : Rc.b1 = Rc.b1)

/-! ### The eight declared forms -/

/-- The marginal floor of this world: a support-novel addition raises the cost by at least 1. -/
theorem floor_holds (S : Finset Dist) (d : Dist)
    (hnov : supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S d) :
    (1 : ℝ) ≤ cost (insert d S) - cost S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h1 : 1 ≤ cost (insert d ∅) :=
      one_le_cost_of_nonempty _ ⟨d, Finset.mem_insert_self d ∅⟩
    rw [cost_empty]
    linarith
  obtain ⟨eta, heta, h⟩ := hnov
  have h1 : 1 ≤ cost S := one_le_cost_of_nonempty S hne
  by_cases hF : ∀ e ∈ S, e.val St.b = false
  · have hwinA : ((calibration () (wholeRes () pA) : NNReal) : ℝ) ≤ cost S + eta := by
      rw [bill_pA]
      linarith
    have hnoA := h pA (servesA S hF) hwinA
    have hdb : d.val St.b = true := by
      apply eq_true_of_ne_false
      intro hf
      refine hnoA ⟨maint () pA, fun _ hr => hr, ?_⟩
      show suffR (maint () pA) (d.val St.b)
      rw [hf]
      exact suff_of_realizes pA false (rfl : false = false)
    obtain ⟨e, he⟩ := hne
    have h2 : 2 ≤ cost (insert d S) := two_le_cost (insert d S)
      ⟨e, Finset.mem_insert_of_mem he, hF e he⟩ ⟨d, Finset.mem_insert_self d S, hdb⟩
    have hc1 : cost S ≤ 1 := cost_le_one_of_allA S hF
    linarith
  · obtain ⟨e, he, het⟩ := exists_true_of_not_all_false S hF
    by_cases hT : ∀ e ∈ S, e.val St.b = true
    · exfalso
      have hwinB : ((calibration () (wholeRes () pB) : NNReal) : ℝ) ≤ cost S + eta := by
        rw [bill_pB]
        linarith
      exact h pB (servesB S hT) hwinB ⟨maint () pB, fun _ hr => hr, b1_suffices_in_pB d⟩
    · exfalso
      have h2 : 2 ≤ cost S := two_le_cost S (exists_false_of_not_all_true S hT) ⟨e, he, het⟩
      have hwin : ((calibration () (wholeRes () pAB) : NNReal) : ℝ) ≤ cost S + eta := by
        rw [bill_pAB]
        linarith
      exact h pAB (servesAll S) hwin ⟨maint () pAB, fun _ hr => hr, suff_pAB d⟩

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
    fun _ _ _ => ⟨maint () pAB, fun _ hr => hr, suff_pAB _, ⟨trivial, fun _ hr => hr⟩⟩
  refine ⟨⟨(), alignP⟩, Set.mem_singleton _, ?_, ?_, pAB, hserve _, St.a, trivial⟩
  · exact Finset.map_nonempty.mpr ⟨dAd, Finset.mem_insert_self _ _⟩
  · refine le_trans (sInf_le ⟨pAB, hserve _, rfl⟩) ?_
    show ((2 : NNReal) : ENNReal) ≤ ((2 : NNReal) : ENNReal)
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
    refine ⟨fun x y h => by rw [cont_inj x y h], ⟨St.a, St.c, ?_⟩, pAB, maint () pAB,
      fun _ hr => hr, suff_pAB ⟨d, hd⟩, ⟨trivial, fun _ hr => hr⟩⟩
    rcases hd with rfl | rfl <;> decide
  · rintro ⟨⟩ d
    exact lt_of_lt_of_le one_pos (one_le_cost_of_nonempty {d} (Finset.singleton_nonempty d))
  · intro g
    show (0 : ℝ) ≤ ((2 : NNReal) : ℝ)
    exact NNReal.coe_nonneg _
  · rintro ⟨⟩
    exact ⟨one_pos, fun S d _ _ _ hnov => floor_holds S d hnov⟩
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K ()) St.a, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-! ### B02 in the proposed r2 form -/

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

theorem meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
      (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
      K Delta maint suff uses :=
  ⟨eight_hold.2.1, fun _ => every_combination_held⟩


/-! ### Costs -/

theorem cost_single_A : cost {dAd} = 1 :=
  le_antisymm
    (cost_le_one_of_allA {dAd} (fun e he => by rw [Finset.mem_singleton.mp he]; rfl))
    (one_le_cost_of_nonempty _ (Finset.singleton_nonempty _))

theorem cost_single_B : cost {dBd} = 1 :=
  le_antisymm
    (cost_le_one_of_allB {dBd} (fun e he => by rw [Finset.mem_singleton.mp he]; rfl))
    (one_le_cost_of_nonempty _ (Finset.singleton_nonempty _))

theorem cost_pair : cost ({dAd} ∪ {dBd}) = 2 :=
  le_antisymm (cost_le_two _)
    (two_le_cost _
      ⟨dAd, Finset.mem_union_left _ (Finset.mem_singleton_self _), dAd_b⟩
      ⟨dBd, Finset.mem_union_right _ (Finset.mem_singleton_self _), dBd_b⟩)

/-! ### The pair -/

/-- The pair as an indexed family: dA at `false`, dB at `true`. -/
def pairD : Bool → Dist
  | false => dAd
  | true => dBd

theorem pairD_b (i : Bool) : (pairD i).val St.b = i := by cases i <;> rfl

theorem rest_b (i : Bool) (d : Dist) (hd : d ∈ (Finset.univ.erase i).image pairD) :
    d.val St.b = !i := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [pairD_b]
  cases i <;> cases j <;> first | rfl | exact absurd rfl hji

theorem rest_nonempty (i : Bool) : ((Finset.univ.erase i).image pairD).Nonempty :=
  ⟨pairD (!i), Finset.mem_image.mpr ⟨!i, Finset.mem_erase.mpr ⟨by cases i <;> decide,
    Finset.mem_univ _⟩, rfl⟩⟩

theorem whole_has_A : ∃ d ∈ Finset.univ.image pairD, d.val St.b = false :=
  ⟨pairD false, Finset.mem_image_of_mem pairD (Finset.mem_univ _), rfl⟩

theorem whole_has_B : ∃ d ∈ Finset.univ.image pairD, d.val St.b = true :=
  ⟨pairD true, Finset.mem_image_of_mem pairD (Finset.mem_univ _), rfl⟩

/-! ### Sufficiency is the records' own -/

theorem sufficiencyCarries : SufficiencyCarries (maint ()) (suff ()) :=
  fun _ _ _ _ _ _ h => h

/-! ### What families need -/

theorem keeps_a1_of_realizes_false (q : Pr) (h : realizes q false) : keeps q Rc.a1 := by
  cases q
  · exact False.elim h
  · exact (rfl : Rc.a1 = Rc.a1)
  · have h' : false = true := h
    cases h'
  · trivial

theorem keeps_b1_of_realizes_true (q : Pr) (h : realizes q true) : keeps q Rc.b1 := by
  cases q
  · exact False.elim h
  · have h' : true = false := h
    cases h'
  · exact (rfl : Rc.b1 = Rc.b1)
  · trivial

/-- A family with a distinction like dA needs a1. -/
theorem a1_needed (S : Finset Dist) (hA : ∃ d ∈ S, d.val St.b = false) :
    Rc.a1 ∈ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro p hp
  exact keeps_a1_of_realizes_false p.val (realizes_false_of_serves p S hp hA)

/-- A family with a distinction like dB needs b1. -/
theorem b1_needed (S : Finset Dist) (hB : ∃ d ∈ S, d.val St.b = true) :
    Rc.b1 ∈ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro p hp
  exact keeps_b1_of_realizes_true p.val (realizes_true_of_serves p S hp hB)

theorem a1_not_needed_allB (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = true) :
    Rc.a1 ∉ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro h
  have h1 : keeps Pr.pb Rc.a1 := h pB (servesB S hS)
  have h2 : Rc.a1 = Rc.b1 := h1
  cases h2

theorem b1_not_needed_allA (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = false) :
    Rc.b1 ∉ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro h
  have h1 : keeps Pr.pa Rc.b1 := h pA (servesA S hS)
  have h2 : Rc.b1 = Rc.a1 := h1
  cases h2

/-! ### The occupant -/

/-- Every family, the empty one included, is held exactly by some protocol, each record at 1. -/
theorem every_family_occupied (S : Finset Dist) :
    ∃ p, IsOccupantOf (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
      (fun _ : Rc => (1 : ℝ)) p S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨pZ, isOccupantOf_empty (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
      (fun _ : Rc => (1 : ℝ)) pZ maint_pZ bill_pZ⟩
  obtain ⟨d0, hd0⟩ := hne
  by_cases hF : ∀ e ∈ S, e.val St.b = false
  · refine ⟨pA, servesA S hF, ?_, ⟨{Rc.a1}, ?_, ?_⟩, fun q hq => ?_⟩
    · intro x hx
      have hx' : x = Rc.a1 := hx
      rw [hx']
      exact a1_needed S ⟨d0, hd0, hF d0 hd0⟩
    · show (↑({Rc.a1} : Finset Rc) : Set Rc) = {x | x = Rc.a1}
      exact Finset.coe_singleton _
    · rw [bill_pA]
      simp
    · rw [bill_pA]
      exact bill_ge_one_of_realizes q _ (realizes_of_serves q S hq d0 hd0)
  · by_cases hT : ∀ e ∈ S, e.val St.b = true
    · refine ⟨pB, servesB S hT, ?_, ⟨{Rc.b1}, ?_, ?_⟩, fun q hq => ?_⟩
      · intro x hx
        have hx' : x = Rc.b1 := hx
        rw [hx']
        exact b1_needed S ⟨d0, hd0, hT d0 hd0⟩
      · show (↑({Rc.b1} : Finset Rc) : Set Rc) = {x | x = Rc.b1}
        exact Finset.coe_singleton _
      · rw [bill_pB]
        simp
      · rw [bill_pB]
        exact bill_ge_one_of_realizes q _ (realizes_of_serves q S hq d0 hd0)
    · have hA := exists_false_of_not_all_true S hT
      have hB := exists_true_of_not_all_false S hF
      refine ⟨pAB, servesAll S, ?_, ⟨{Rc.a1, Rc.b1}, ?_, ?_⟩, fun q hq => ?_⟩
      · intro x _
        cases x
        · exact a1_needed S hA
        · exact b1_needed S hB
      · ext x
        constructor
        · intro _
          trivial
        · intro _
          cases x <;> simp
      · rw [bill_pAB]
        have h1 : Rc.a1 ∉ ({Rc.b1} : Finset Rc) := by decide
        rw [Finset.sum_insert h1, Finset.sum_singleton]
        norm_num
      · rw [bill_pAB]
        exact le_of_eq (bill_of_both q (realizes_false_of_serves q S hq hA)
          (realizes_true_of_serves q S hq hB)).symm

/-- Something holds any family with its parts, each record it keeps costing 1. -/
theorem occupant_holds_with_parts_at_unit (S0 : Finset Dist) :
    ∃ p, OccupantHoldsWithPartsAtUnit (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
      (fun _ : Rc => (1 : ℝ)) 1 p S0 := by
  obtain ⟨p, hp⟩ := every_family_occupied S0
  exact ⟨p, ⟨hp, fun S _ _ => every_family_occupied S⟩, one_pos, fun _ _ => rfl⟩

/-- The occupant statement holds in full for every family, each record at 1. -/
theorem meets_in_full (S0 : Finset Dist) :
    ∃ p, OccupantStatementInFull (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
      (fun _ : Rc => (1 : ℝ)) 1 p S0 := by
  obtain ⟨p, hp⟩ := occupant_holds_with_parts_at_unit S0
  exact ⟨p, hp, holdingNothingFree⟩

/-! ### Each member has a record of its own, and K1's typed conditions hold -/

/-- Held alone, dA needs a1 and dB does not; held alone, dB needs b1 and dA does not. Each at cost 1. -/
theorem pair_has_own_paid_record :
    SourceHasOwnPaidRecord (fun _ : Rc => (1 : ℝ)) (maint ()) (suff ()) (uses ()) pairD := by
  intro i
  cases i
  · refine ⟨Rc.a1, (by norm_num : (0 : ℝ) < 1), ?_, ?_⟩
    · exact a1_needed _ ⟨pairD false, Finset.mem_singleton_self _, rfl⟩
    · exact a1_not_needed_allB _ (fun d hd => rest_b false d hd)
  · refine ⟨Rc.b1, (by norm_num : (0 : ℝ) < 1), ?_, ?_⟩
    · exact b1_needed _ ⟨pairD true, Finset.mem_singleton_self _, rfl⟩
    · exact b1_not_needed_allA _ (fun d hd => rest_b true d hd)

/-- K1's typed conditions hold for the pair's score at one unit a record: the own-record clause is all
that theorem uses. -/
theorem pair_meets_K1 :
    IsBilinear (VP := Bool → ℝ) (VE := Bool → ℝ)
        (tableForm (sourcePartyScore (fun _ : Rc => (1 : ℝ)) (maint ()) (suff ()) (uses ()) pairD)) ∧
      FaithfulNonnegDiagonal
        (tableForm (sourcePartyScore (fun _ : Rc => (1 : ℝ)) (maint ()) (suff ()) (uses ()) pairD))
        (LinearEquiv.refl ℝ (Bool → ℝ)) :=
  source_party_score_meets_K1 (fun _ : Rc => (1 : ℝ)) (fun _ => zero_le_one) (maint ()) (suff ())
    (uses ()) pairD pair_has_own_paid_record

/-! ### dA is not support-novel over dB -/

/-- Over a nonempty family of distinctions like dB, dA is not support-novel: the protocol for dB is as
cheap as any for that family, and it keeps b1, which is sufficient for dA. -/
theorem dA_not_novel_over_allB (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = true)
    (hne : S.Nonempty) :
    ¬ supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S dAd := by
  rintro ⟨eta, heta, h⟩
  have h1 : 1 ≤ cost S := one_le_cost_of_nonempty S hne
  have hwin : ((calibration () (wholeRes () pB) : NNReal) : ℝ) ≤ cost S + eta := by
    rw [bill_pB]
    linarith
  exact h pB (servesB S hS) hwin ⟨maint () pB, fun _ hr => hr, b1_suffices_in_pB dAd⟩

/-- dB is support-novel over a nonempty family of distinctions like dA. -/
theorem novel_B_over_allA (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = false) (hne : S.Nonempty) :
    supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S dBd := by
  refine ⟨1 / 2, by norm_num, fun p hp hbill => ?_⟩
  rintro ⟨sigma, hsub, hsuff⟩
  obtain ⟨d, hd⟩ := hne
  have h1 : realizes p.val false := realizes_false_of_serves p S hp ⟨d, hd, hS d hd⟩
  have hc : cost S ≤ 1 := cost_le_one_of_allA S hS
  have hbill' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ cost S + 1 / 2 := hbill
  have hsuff' : suffR sigma true := hsuff
  have hk : keeps p.val Rc.b1 := by
    rcases hsuff' with hx | ⟨hv, _⟩
    · exact hsub hx
    · cases hv
  obtain ⟨q, hq⟩ := p
  cases q
  · exact h1
  · have hk' : Rc.b1 = Rc.a1 := hk
    cases hk'
  · have h1' : false = true := h1
    cases h1'
  · have h3 : ((calibration () (wholeRes () (⟨Pr.pab, hq⟩ : {p : Pr // p ∈ protocols ()})) : NNReal) : ℝ)
        = 2 := bill_pAB
    rw [h3] at hbill'
    linarith

/-- The pair is within capacity. -/
theorem pair_admissible :
    familyAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) 2
      (Finset.univ.image pairD) :=
  ⟨⟨pAB, servesAll _⟩, cost_le_two _⟩

/-- The pair is not counted as first typed: dA is not support-novel over dB. -/
theorem pair_not_first_typed :
    ¬ (familyAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) 2
        (Finset.univ.image pairD) ∧
      (∀ i : Bool, (fun _ : Dist => True) (pairD i)) ∧
      ∀ i : Bool, supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
        ((Finset.univ.erase i).image pairD) (pairD i)) :=
  fun h => dA_not_novel_over_allB _ (fun d hd => rest_b false d hd) (rest_nonempty false)
    (h.2.2 false)

/-! ### A record kept, sufficient, and not used -/

/-- The protocol for dB keeps a set of records sufficient for dA, and does not serve dA. -/
theorem kept_not_used :
    (∃ sigma : Set Rc, sigma ⊆ maint () pB ∧ suff () pB sigma dAd) ∧
      ¬ ∃ sigma : Set Rc, sigma ⊆ maint () pB ∧ suff () pB sigma dAd ∧ uses () pB dAd sigma := by
  refine ⟨⟨maint () pB, fun _ hr => hr, b1_suffices_in_pB dAd⟩, fun h => ?_⟩
  have h1 : realizes Pr.pb (dAd.val St.b) := (serves_iff pB dAd).mp h
  have h2 : false = true := h1
  cases h2

theorem not_keptSufficientServes : ¬ KeptSufficientServes (maint ()) (suff ()) (uses ()) :=
  fun h => kept_not_used.2 (h pB dAd kept_not_used.1)

/-! ### All of it in one statement -/

/-- In one world: the eight declared forms; B02 with its second sentence; the occupant statement in full
for every family; sufficiency the records' own; the pair within capacity; each member with a paid record
of its own; K1's faithful diagonal holding at one unit a record; and dA not support-novel over dB. A
protocol keeps a record sufficient for a distinction and does not serve it. -/
theorem world_meets_everything_and_own_record_without_novelty :
    EightHold ∧
      APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
        (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
        K Delta maint suff uses ∧
      (∀ S0 : Finset Dist, ∃ p, OccupantStatementInFull (wholeRes ()) (calibration ()) (maint ())
        (suff ()) (uses ()) (fun _ : Rc => (1 : ℝ)) 1 p S0) ∧
      SufficiencyCarries (maint ()) (suff ()) ∧
      familyAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) 2
        (Finset.univ.image pairD) ∧
      SourceHasOwnPaidRecord (fun _ : Rc => (1 : ℝ)) (maint ()) (suff ()) (uses ()) pairD ∧
      FaithfulNonnegDiagonal
        (tableForm (sourcePartyScore (fun _ : Rc => (1 : ℝ)) (maint ()) (suff ()) (uses ()) pairD))
        (LinearEquiv.refl ℝ (Bool → ℝ)) ∧
      ¬ supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
        ((Finset.univ.erase false).image pairD) (pairD false) ∧
      ¬ KeptSufficientServes (maint ()) (suff ()) (uses ()) :=
  ⟨eight_hold, meets_B02_r2, meets_in_full, sufficiencyCarries, pair_admissible,
    pair_has_own_paid_record, pair_meets_K1.2,
    dA_not_novel_over_allB _ (fun d hd => rest_b false d hd) (rest_nonempty false),
    not_keptSufficientServes⟩

end APFB06.KeptNotUsedWorld
