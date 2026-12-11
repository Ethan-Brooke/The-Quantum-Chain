/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-15; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper1_familyCost_additivity_and_two_worlds
title: The costs of two families add when protocols can be run side by side and taken apart; in two worlds where all eight declared forms hold and the two distinctions have no record in common, the pair costs more than the sum in one and less in the other
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-15 07:36 HST: "Yes", to this seat's "Shall I check that second route next?" The
 route: the codebank proves additivity of cost over independent parts from locality and independence
 (check_L_cost, sub-lemma C2), so perhaps less than "the bill is a sum" has to be a commitment.
 TEE_UP_ledger_completeness_option_C_2026-11-15, section 5.
 Paper 1 v5.15:796-801 (L_cost, "Pricing on an Additive Count Model": the count-only and equal-generator
 assumptions "contain the pricing restriction") and 803-805 (L_loc, "locality under a product model": the
 hypotheses include that "the joint bill is the sum of local bills", and neither a scalar capacity nor
 L_cost supplies the product hypothesis). Paper 1 Supplement v9.28:2426-2500 (factorized support and the
 additivity theorem, under its factorization hypotheses). Codebank apf/core.py: check_L_loc (1602) records
 that it compares supplied numbers and does not establish an additive joint bill or locality; check_T_M
 (4910) records that its legs exhibit the mechanism on declared instances. apf/delta_calculus.py,
 check_T_cost_count_characterization (588), clause X2.
consumes_inputs: none as hypotheses. In the two worlds declared forms are PROVED of supplied data, which
 certifies nothing about the physical inputs.
theorems, on any source data of the declared forms:
 - (familyCost_union_ge_of_split) if every protocol serving both families bills at least what some
   protocol serving the one and some protocol serving the other bill together, the cost of the union is at
   least the sum.
 - (familyCost_union_eq_of_join_and_split) with that and the join clause of
   Thm_APFPaper1_familyCost_subadditive_of_join, the costs add.
 - (familyCost_union_eq_of_disjoint_needs) where the bill is the sum of the costs of the records kept and
   availability holds at the two families and their union, families that need no record in common have
   costs that add.
the overhead world (APFB06.OverheadWorld, of Thm_APFPaper5_K1_bill_not_a_sum_world, unchanged): bills 1, 1
 and 3.
 - (no_shared_no_joint_record) the two distinctions need no record in common, and the pair needs no record
   that neither needs alone.
 - (cost_single_A, cost_single_B, cost_pair, pair_costs_more) the costs are 1, 1 and 3.
 - (eight_hold_no_common_record_and_cost_above_the_sum) the above with all eight declared forms, B02 with
   its second sentence.
the discount world (APFB06.DiscountWorld, new): the same states, distinctions, processes and two records;
 the bills are 2, 2 and 3. A copy of the residue world's block with those changes. Capacity 3, floor 1.
 - (eight_hold, meets_B02_r2) all eight declared forms hold, B02 with its second sentence.
 - (no_shared_no_joint_record, cost_single_A, cost_single_B, cost_pair, pair_costs_less) no record in
   common, no joint record, costs 2, 2 and 3.
 - (eight_hold_no_common_record_and_cost_below_the_sum) the above together.
reading: that the costs of two families with no record in common add is independent of the eight declared
 forms as encoded, in both directions. The join clause fails in the overhead world and the split clause in
 the discount world. A locality premise would have to supply both; Paper 1 v5.15 states locality under a
 product model that assumes the joint bill is the sum of the local bills, so it cannot be used to derive
 that.
not claimed: that either world is a physical context; independence for the physical inputs as the author
 means them; anything about the codebank's grades, which are the author's. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Theorems.Thm_APFPaper5_K1_bill_not_a_sum_world
import Theorems.Thm_APFPaper1_familyCost_subadditive_of_join
import Theorems.Thm_APFPaper1_supportNovel_of_private_record
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Source APFPaper5.K1

/-! ### When the costs of two families add -/

namespace APFPaper1.Source

section
variable {D P R Record : Type*} [DecidableEq D]
  (wholeResource : P → R) (calibration : R → NNReal)
  (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

/-- The split clause gives the other half: if every protocol serving both families bills at least what
some protocol serving the one and some protocol serving the other bill together, the cost of the union is
at least the sum of the two costs. -/
theorem familyCost_union_ge_of_split (S T : Finset D)
    (hST : familyFeasible maintained sufficient usesToRealize (S ∪ T))
    (hsplit : ∀ pq : P,
      (∀ d ∈ S ∪ T, ∃ sigma : Set Record,
        sigma ⊆ maintained pq ∧ sufficient pq sigma d ∧ usesToRealize pq d sigma) →
      ∃ p q : P,
        (∀ d ∈ S, ∃ sigma : Set Record,
          sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ∧
        (∀ d ∈ T, ∃ sigma : Set Record,
          sigma ⊆ maintained q ∧ sufficient q sigma d ∧ usesToRealize q d sigma) ∧
        (calibration (wholeResource p) : ℝ) + (calibration (wholeResource q) : ℝ) ≤
          (calibration (wholeResource pq) : ℝ)) :
    familyCost wholeResource calibration maintained sufficient usesToRealize S +
        familyCost wholeResource calibration maintained sufficient usesToRealize T ≤
      familyCost wholeResource calibration maintained sufficient usesToRealize (S ∪ T) := by
  obtain ⟨p0, hp0⟩ := hST
  refine le_csInf ⟨_, p0, hp0, rfl⟩ ?_
  rintro c ⟨pq, hpq, rfl⟩
  obtain ⟨p, q, hp, hq, hle⟩ := hsplit pq hpq
  have h1 := familyCost_le_bill wholeResource calibration maintained sufficient usesToRealize S p hp
  have h2 := familyCost_le_bill wholeResource calibration maintained sufficient usesToRealize T q hq
  linarith

/-- With both clauses, the join and the split, the cost of the union is the sum of the two costs. -/
theorem familyCost_union_eq_of_join_and_split (S T : Finset D)
    (hS : familyFeasible maintained sufficient usesToRealize S)
    (hT : familyFeasible maintained sufficient usesToRealize T)
    (hST : familyFeasible maintained sufficient usesToRealize (S ∪ T))
    (hjoin : ∀ p q : P,
      (∀ d ∈ S, ∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) →
      (∀ d ∈ T, ∃ sigma : Set Record,
        sigma ⊆ maintained q ∧ sufficient q sigma d ∧ usesToRealize q d sigma) →
      ∃ pq : P,
        (∀ d ∈ S ∪ T, ∃ sigma : Set Record,
          sigma ⊆ maintained pq ∧ sufficient pq sigma d ∧ usesToRealize pq d sigma) ∧
        (calibration (wholeResource pq) : ℝ) ≤
          (calibration (wholeResource p) : ℝ) + (calibration (wholeResource q) : ℝ))
    (hsplit : ∀ pq : P,
      (∀ d ∈ S ∪ T, ∃ sigma : Set Record,
        sigma ⊆ maintained pq ∧ sufficient pq sigma d ∧ usesToRealize pq d sigma) →
      ∃ p q : P,
        (∀ d ∈ S, ∃ sigma : Set Record,
          sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ∧
        (∀ d ∈ T, ∃ sigma : Set Record,
          sigma ⊆ maintained q ∧ sufficient q sigma d ∧ usesToRealize q d sigma) ∧
        (calibration (wholeResource p) : ℝ) + (calibration (wholeResource q) : ℝ) ≤
          (calibration (wholeResource pq) : ℝ)) :
    familyCost wholeResource calibration maintained sufficient usesToRealize (S ∪ T) =
      familyCost wholeResource calibration maintained sufficient usesToRealize S +
        familyCost wholeResource calibration maintained sufficient usesToRealize T :=
  le_antisymm
    (familyCost_union_le_of_join wholeResource calibration maintained sufficient usesToRealize S T hS
      hT hjoin)
    (familyCost_union_ge_of_split wholeResource calibration maintained sufficient usesToRealize S T
      hST hsplit)

variable [DecidableEq Record] (kept : P → Finset Record) (fam : D → Finset Record)
  (cost : Record → NNReal)

/-- Where the bill is the sum of the costs of the records kept and availability holds at the two
families and at their union, families that need no record in common have costs that add. -/
theorem familyCost_union_eq_of_disjoint_needs
    (hbill : ∀ p : P, (calibration (wholeResource p) : ℝ) = ∑ r ∈ kept p, (cost r : ℝ))
    (hkept : ∀ p : P, maintained p = (↑(kept p) : Set Record))
    (hneed : ∀ (p : P) (sigma : Set Record) (d : D),
      sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (S T : Finset D)
    (hdisj : Disjoint (S.biUnion fam) (T.biUnion fam))
    (havS : ∃ p : P, kept p = S.biUnion fam ∧ ∀ d ∈ S, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma)
    (havT : ∃ p : P, kept p = T.biUnion fam ∧ ∀ d ∈ T, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma)
    (havST : ∃ p : P, kept p = (S ∪ T).biUnion fam ∧ ∀ d ∈ S ∪ T, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) :
    familyCost wholeResource calibration maintained sufficient usesToRealize (S ∪ T) =
      familyCost wholeResource calibration maintained sufficient usesToRealize S +
        familyCost wholeResource calibration maintained sufficient usesToRealize T := by
  rw [familyCost_eq_sum_of_available wholeResource calibration maintained sufficient usesToRealize
      kept fam cost hbill hkept hneed (S ∪ T) havST,
    familyCost_eq_sum_of_available wholeResource calibration maintained sufficient usesToRealize
      kept fam cost hbill hkept hneed S havS,
    familyCost_eq_sum_of_available wholeResource calibration maintained sufficient usesToRealize
      kept fam cost hbill hkept hneed T havT,
    Finset.union_biUnion, Finset.sum_union hdisj]

end

end APFPaper1.Source

/-! ### The overhead world: no record in common, and the pair costs more than the sum -/

namespace APFB06.OverheadWorld

theorem dAd_b : dAd.val St.b = false := rfl
theorem dBd_b : dBd.val St.b = true := rfl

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

/-- The two distinctions need no record in common, and the pair needs no record that neither needs
alone: there is no shared record and no joint record. -/
theorem no_shared_no_joint_record :
    (∀ r : Rc, ¬ (r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∧
        r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd})) ∧
      ∀ r : Rc, r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) ({dAd} ∪ {dBd}) →
        r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∨
          r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd} := by
  have hA : Rc.ra ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} :=
    ra_needed _ ⟨dAd, Finset.mem_singleton_self _, dAd_b⟩
  have hB : Rc.rb ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd} :=
    rb_needed _ ⟨dBd, Finset.mem_singleton_self _, dBd_b⟩
  have hAn : Rc.rb ∉ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} :=
    rb_not_needed _ (fun d hd => by rw [Finset.mem_singleton.mp hd]; rfl)
  have hBn : Rc.ra ∉ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd} :=
    ra_not_needed _ (fun d hd => by rw [Finset.mem_singleton.mp hd]; rfl)
  constructor
  · intro r
    cases r
    · exact fun h => hBn h.2
    · exact fun h => hAn h.1
  · intro r _
    cases r
    · exact Or.inl hA
    · exact Or.inr hB

/-- The pair costs more than the two costs together. -/
theorem pair_costs_more :
    cost {dAd} + cost {dBd} < cost ({dAd} ∪ {dBd}) := by
  rw [cost_pair, cost_single_A, cost_single_B]
  norm_num

/-- All eight declared forms hold, the two distinctions have no record in common and no joint record,
and the cost of the pair is more than the sum of the two costs. -/
theorem eight_hold_no_common_record_and_cost_above_the_sum :
    EightHold ∧
      APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
        (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
        K Delta maint suff uses ∧
      ((∀ r : Rc, ¬ (r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∧
          r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd})) ∧
        ∀ r : Rc, r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) ({dAd} ∪ {dBd}) →
          r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∨
            r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd}) ∧
      cost {dAd} + cost {dBd} < cost ({dAd} ∪ {dBd}) :=
  ⟨eight_hold, meets_B02_r2, no_shared_no_joint_record, pair_costs_more⟩

end APFB06.OverheadWorld

/-! ### The discount world: no record in common, and the pair costs less than the sum -/

namespace APFB06.DiscountWorld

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
  | .pa => 2
  | .pb => 2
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

theorem bill_pA : ((calibration () (wholeRes () pA) : NNReal) : ℝ) = 2 := by
  show ((2 : NNReal) : ℝ) = 2
  norm_num

theorem bill_pB : ((calibration () (wholeRes () pB) : NNReal) : ℝ) = 2 := by
  show ((2 : NNReal) : ℝ) = 2
  norm_num

theorem bill_pAB : ((calibration () (wholeRes () pAB) : NNReal) : ℝ) = 3 := by
  show ((3 : NNReal) : ℝ) = 3
  norm_num

theorem bill_ge_two (p : {p : Pr // p ∈ protocols ()}) :
    (2 : ℝ) ≤ ((calibration () (wholeRes () p) : NNReal) : ℝ) := by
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

theorem two_le_cost (S : Finset Dist) : 2 ≤ cost S := by
  rw [cost_eq]
  refine le_csInf (billSet_nonempty S) ?_
  rintro c ⟨p, _, rfl⟩
  exact bill_ge_two p

theorem cost_le_three (S : Finset Dist) : cost S ≤ 3 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pAB, servesAll S, bill_pAB⟩

theorem servesA (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = false) : ServesFam pA S :=
  fun d hd => (serves_iff pA d).mpr (by rw [h d hd]; exact (rfl : Rc.ra = Rc.ra))

theorem servesB (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = true) : ServesFam pB S :=
  fun d hd => (serves_iff pB d).mpr (by rw [h d hd]; exact (rfl : Rc.rb = Rc.rb))

theorem cost_le_two_of_allA (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = false) : cost S ≤ 2 := by
  rw [cost_eq]
  exact csInf_le (billSet_bdd S) ⟨pA, servesA S h, bill_pA⟩

theorem cost_le_two_of_allB (S : Finset Dist) (h : ∀ d ∈ S, d.val St.b = true) : cost S ≤ 2 := by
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
  have h1 : 2 ≤ cost S := two_le_cost S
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
      have hc1 : cost S ≤ 2 := cost_le_two_of_allA S hF
      linarith
  · obtain ⟨e, he, het⟩ := exists_true_of_not_all_false S hF
    by_cases hT : ∀ e ∈ S, e.val St.b = true
    · have hc1 : cost S ≤ 2 := cost_le_two_of_allB S hT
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
    exact lt_of_lt_of_le two_pos (two_le_cost {d})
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

theorem cost_single_A : cost {dAd} = 2 :=
  le_antisymm
    (cost_le_two_of_allA {dAd} (fun e he => by rw [Finset.mem_singleton.mp he]; rfl))
    (two_le_cost _)

theorem cost_single_B : cost {dBd} = 2 :=
  le_antisymm
    (cost_le_two_of_allB {dBd} (fun e he => by rw [Finset.mem_singleton.mp he]; rfl))
    (two_le_cost _)

theorem cost_pair : cost ({dAd} ∪ {dBd}) = 3 :=
  le_antisymm (cost_le_three _)
    (three_le_cost _
      ⟨dAd, Finset.mem_union_left _ (Finset.mem_singleton_self _), dAd_b⟩
      ⟨dBd, Finset.mem_union_right _ (Finset.mem_singleton_self _), dBd_b⟩)

/-- The two distinctions need no record in common, and the pair needs no record that neither needs
alone: there is no shared record and no joint record. -/
theorem no_shared_no_joint_record :
    (∀ r : Rc, ¬ (r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∧
        r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd})) ∧
      ∀ r : Rc, r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) ({dAd} ∪ {dBd}) →
        r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∨
          r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd} := by
  have hA : Rc.ra ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} := by
    intro p hp
    exact keeps_ra_of_serves p _ hp dAd (Finset.mem_singleton_self _) dAd_b
  have hB : Rc.rb ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd} := by
    intro p hp
    exact keeps_rb_of_serves p _ hp dBd (Finset.mem_singleton_self _) dBd_b
  have hAn : Rc.rb ∉ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} := by
    intro h
    have h1 : keeps Pr.pa Rc.rb :=
      h pA (servesA {dAd} (fun d hd => by rw [Finset.mem_singleton.mp hd]; rfl))
    have h2 : Rc.rb = Rc.ra := h1
    cases h2
  have hBn : Rc.ra ∉ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd} := by
    intro h
    have h1 : keeps Pr.pb Rc.ra :=
      h pB (servesB {dBd} (fun d hd => by rw [Finset.mem_singleton.mp hd]; rfl))
    have h2 : Rc.ra = Rc.rb := h1
    cases h2
  constructor
  · intro r
    cases r
    · exact fun h => hBn h.2
    · exact fun h => hAn h.1
  · intro r _
    cases r
    · exact Or.inl hA
    · exact Or.inr hB

/-- The pair costs less than the two costs together. -/
theorem pair_costs_less :
    cost ({dAd} ∪ {dBd}) < cost {dAd} + cost {dBd} := by
  rw [cost_pair, cost_single_A, cost_single_B]
  norm_num

/-- All eight declared forms hold, the two distinctions have no record in common and no joint record,
and the cost of the pair is less than the sum of the two costs. -/
theorem eight_hold_no_common_record_and_cost_below_the_sum :
    EightHold ∧
      APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
        (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
        K Delta maint suff uses ∧
      ((∀ r : Rc, ¬ (r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∧
          r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd})) ∧
        ∀ r : Rc, r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) ({dAd} ∪ {dBd}) →
          r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∨
            r ∈ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd}) ∧
      cost ({dAd} ∪ {dBd}) < cost {dAd} + cost {dBd} :=
  ⟨eight_hold, meets_B02_r2, no_shared_no_joint_record, pair_costs_less⟩

end APFB06.DiscountWorld
