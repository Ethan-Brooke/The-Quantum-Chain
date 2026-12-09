/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-13; not
 gated, not reviewed, not released, not built on the build box)
name: APFB06_subadditivity_worlds
title: The eight declared forms and both readings of 2026-11-13 hold in one supplied world where family cost is subadditive and in another where it is not
inputs_revision: 2026-10-04.1 for the eight declared forms as encoded. Revised 2026-11-14 (v2) so that the
 second world also meets the sentence added to B02 at revision 2026-11-14.1: see Thm_APFB06_worlds_meet_B02_r2.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the eight declared-input definition nodes, unchanged. RULING_joint_class_2026-11-13 and
 RULING_held_relation_reading_2026-11-13 (the two readings). Def_APFPaper5_K1_SharedCost (seat 01WrrBvu).
 Thm_APFB06_held_relation_worlds (the relation world). Supplement v9.28:1779-1781 (the residue kappa_int),
 1805 and 7313 (it may be positive: coupling overhead, C4), 2426-2470 (additivity only under factorized
 support). Codebank apf/delta_calculus.py: Delta = epsilon * (J - R), sign not fixed (note F2); world W1,
 two anchors and one irreducibly joint term.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
first world (APFB06.RelationWorld, unchanged): (cost_subadditive) cost of S ∪ T is at most cost of S plus
 cost of T, for all families. (join_holds) the join clause holds there.
second world (APFB06.ResidueWorld): raw states a, b, c, e with four different continuation relations. Two
 distinctions: dA, true at a and e; dB, true at a and b. (v1 had no state e, so no state held dA without
 dB; v2 adds it and changes nothing else.) Three records ra, rb, rj and three protocols: one
 keeps ra and bills 1, one keeps rb and bills 1, one keeps ra, rb and rj and bills 3. No admitted protocol
 keeps ra and rb alone. Capacity 3, floor 1. The alignment sits at a and carries both distinctions.
 (eight_hold) all eight declared forms hold, B06 at the extensional joint class on the physical domain.
 (alignments_hold_relation) every actual joint alignment holds a relation. (bill_eq_number_kept) each bill
 is the number of records the protocol keeps. (cost_single_A, cost_single_B, cost_pair) the costs are 1, 1
 and 3. (not_subadditive) the cost of the pair exceeds the sum of the two costs. (sharedCost_eq) the
 shared cost of the two singletons is -1. (no_join) no protocol serves both for at most the two bills
 together: the join clause of Thm_APFPaper1_familyCost_subadditive_of_join fails.
reading: subadditivity of family cost is independent of the eight declared forms as encoded, with B06 read
 under both rulings. Bills that are sums over kept records do not give it either: what is missing is that
 the admitted protocols are closed under running two of them side by side.
not_claimed: independence from the physical inputs as the author means them; that either world is a
 physical context; anything about the hold sentence or the occupant binding, which are not typed here.
-/
import Theorems.Thm_APFB06_held_relation_worlds
import Definitions.Def_APFPaper5_K1_SharedCost
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Source

/-! ### First world: the relation world is subadditive -/

namespace APFB06.RelationWorld

theorem cost_subadditive (S T : Finset Dist) : cost (S ∪ T) ≤ cost S + cost T := by
  have h1 := cost_le_two (S ∪ T)
  have h2 := one_le_cost S
  have h3 := one_le_cost T
  linarith

/-- The join clause holds here: the full protocol serves everything and bills at most any two bills
together. So the hypothesis of Thm_APFPaper1_familyCost_subadditive_of_join is met in a world of the
eight declared forms. -/
theorem join_holds (S T : Finset Dist) (p q : {p : Bool // p ∈ protocols ()}) :
    ∃ pq : {p : Bool // p ∈ protocols ()}, ServesFam pq (S ∪ T) ∧
      ((calibration () (wholeRes () pq) : NNReal) : ℝ) ≤
        ((calibration () (wholeRes () p) : NNReal) : ℝ) +
          ((calibration () (wholeRes () q) : NNReal) : ℝ) := by
  refine ⟨pF, servesAll _, ?_⟩
  have h1 := bill_ge_one p
  have h2 := bill_ge_one q
  rw [bill_pF]
  linarith

end APFB06.RelationWorld

/-! ### Second world: holding the pair needs a record neither member needs -/

namespace APFB06.ResidueWorld

inductive St
  | a | b | c | e
  deriving DecidableEq

/-- The processes: the protocol for dA, the protocol for dB, the protocol for both. -/
inductive Pr
  | pa | pb | pab
  deriving DecidableEq

/-- The records: one for dA, one for dB, one that only the pair's protocol keeps. -/
inductive Rc
  | ra | rb | rj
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

theorem dAd_b : dAd.val St.b = false := rfl
theorem dBd_b : dBd.val St.b = true := rfl

/-- The occupant's alignment holds a relation: dB is tested and needs a record the family of dA does
not need. -/
theorem alignment_holds_relation :
    APFB06.AlignmentHoldsRelation (K ()) (Delta ()) (hresp ()) (wholeRes ()) (calibration ())
      (maint ()) (suff ()) (uses ()) (fun _ => True) alignP := by
  refine ⟨{dAd}, dBd, Finset.singleton_nonempty _, ?_, ?_, trivial, ?_⟩
  · exact fun h => dBd_ne_dAd (Finset.mem_singleton.mp h)
  · intro d hd
    rw [held_eq]
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    · rw [Finset.mem_singleton.mp h]
      exact Finset.mem_insert_self _ _
  · refine ⟨1 / 2, by norm_num, fun p hp hwin => ?_⟩
    rintro ⟨s, hs, hd⟩
    have hkb : keeps p.val Rc.rb := hs hd
    have hka : keeps p.val Rc.ra :=
      keeps_ra_of_serves p {dAd} hp dAd (Finset.mem_singleton_self _) dAd_b
    have hc : cost {dAd} ≤ 1 :=
      cost_le_one_of_allA {dAd} (fun e he => by rw [Finset.mem_singleton.mp he]; rfl)
    have hb := bill_of_both p hka hkb
    have hwin' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ cost {dAd} + 1 / 2 := hwin
    rw [hb] at hwin'
    linarith

/-- The reading of 2026-11-13 holds here: every actual joint alignment holds a relation. -/
theorem alignments_hold_relation :
    ∀ o : Sigma fun g => APFB06.OriginalAlignment (K g)
        (APFB06.physicalDomain (K g) (Delta g) (hresp g)),
      o ∈ actualJointP →
      APFB06.AlignmentHoldsRelation (K o.1) (Delta o.1) (hresp o.1) (wholeRes o.1)
        (calibration o.1) (maint o.1) (suff o.1) (uses o.1) (fun _ => True) o.2 := by
  intro o ho
  have ho' : o = ⟨(), alignP⟩ := ho
  subst ho'
  exact alignment_holds_relation

/-- The records each protocol keeps, as a finite set. -/
def kept : Pr → Finset Rc
  | .pa => {Rc.ra}
  | .pb => {Rc.rb}
  | .pab => {Rc.ra, Rc.rb, Rc.rj}

theorem keeps_iff_mem_kept (p : Pr) (r : Rc) : keeps p r ↔ r ∈ kept p := by
  cases p <;> cases r <;> simp [keeps, kept]

/-- Each bill is the number of records the protocol keeps: bills are sums of unit record costs. -/
theorem bill_eq_number_kept (p : Pr) : ((calibration () p : NNReal) : ℝ) = ((kept p).card : ℝ) := by
  cases p
  · show ((1 : NNReal) : ℝ) = ((({Rc.ra} : Finset Rc).card : ℕ) : ℝ)
    simp
  · show ((1 : NNReal) : ℝ) = ((({Rc.rb} : Finset Rc).card : ℕ) : ℝ)
    simp
  · have hc : ({Rc.ra, Rc.rb, Rc.rj} : Finset Rc).card = 3 := by decide
    show ((3 : NNReal) : ℝ) = ((({Rc.ra, Rc.rb, Rc.rj} : Finset Rc).card : ℕ) : ℝ)
    rw [hc]
    norm_num

theorem cost_single_A : cost {dAd} = 1 :=
  le_antisymm
    (cost_le_one_of_allA {dAd} (fun e he => by rw [Finset.mem_singleton.mp he]; rfl))
    (one_le_cost _)

theorem cost_single_B : cost {dBd} = 1 :=
  le_antisymm
    (cost_le_one_of_allB {dBd} (fun e he => by rw [Finset.mem_singleton.mp he]; rfl))
    (one_le_cost _)

theorem cost_pair : cost ({dAd} ∪ {dBd}) = 3 :=
  le_antisymm (cost_le_three _)
    (three_le_cost _
      ⟨dAd, Finset.mem_union_left _ (Finset.mem_singleton_self _), dAd_b⟩
      ⟨dBd, Finset.mem_union_right _ (Finset.mem_singleton_self _), dBd_b⟩)

/-- Family cost is not subadditive in this world. -/
theorem not_subadditive : ¬ (cost ({dAd} ∪ {dBd}) ≤ cost {dAd} + cost {dBd}) := by
  rw [cost_pair, cost_single_A, cost_single_B]
  norm_num

/-- The shared cost of the two singletons is negative. -/
theorem sharedCost_eq : APFPaper5.K1.sharedCost cost {dAd} {dBd} = -1 := by
  unfold APFPaper5.K1.sharedCost
  rw [cost_pair, cost_single_A, cost_single_B]
  norm_num

/-- The join clause fails: no protocol serves both distinctions for at most the two bills together. -/
theorem no_join : ¬ ∃ p : {p : Pr // p ∈ protocols ()}, ServesFam p ({dAd} ∪ {dBd}) ∧
    ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤
      ((calibration () (wholeRes () pA) : NNReal) : ℝ) +
        ((calibration () (wholeRes () pB) : NNReal) : ℝ) := by
  rintro ⟨p, hp, hle⟩
  have hka : keeps p.val Rc.ra := keeps_ra_of_serves p _ hp dAd
    (Finset.mem_union_left _ (Finset.mem_singleton_self _)) dAd_b
  have hkb : keeps p.val Rc.rb := keeps_rb_of_serves p _ hp dBd
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) dBd_b
  rw [bill_of_both p hka hkb, bill_pA, bill_pB] at hle
  norm_num at hle

end APFB06.ResidueWorld
