/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_in_the_world_of_marks_with_anything_inside_a_family_is_counted_just_when_its_distinctions_are_distinct_K1_holds_of_it_and_its_score_is_a_records_cost_on_the_diagonal_nought_off_it
title: In the world of marks with anything inside, a family is counted exactly when its distinctions are distinct, with the own-record clause proved and not supposed; so the ruled K1 node holds of every such family, and its score is the cost of the member's one record on the diagonal and nought off it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 12:12 Pacific time: "Yes - note there for you now", in answer to
 this seat's question "Do you want us to work straight through the mailbox under the one plan, with only
 rulings, releases and anything outside the plan coming back to you?"
 (RULING_the_two_seats_work_straight_through_the_mailbox_under_the_one_plan_2026-11-26). The note he names
 is the other seat's condition note on K1 (session EthanBrooke-01WrrBvt, 11:10 Pacific, sha256
 342bd7afd0b1a73fae973728890a9eb1d5e5002536db673e615c9f896fd95037), which says of K1's condition, the
 own-record clause: "Prove it; do not suppose it." and "Then read the score off." That note is the other
 seat's page; it is acted on under the author's word and is not an instruction of itself.
 CONSULTED FIRST. The other seat's two notes on K1 and its messages 004 and 005, read in full today. The
 K1 node of the pull-back seat's bundle v56, Thm_APFPaper5_K1_identity_exchange (sha256
 13194b198d7b78d612b3a63f55b0fa434cb5444d5b518f652831b097ff76151a), read in full today, with the
 definition files it is stated on. THE RULED K1 NODE, in the pull-back seat's bundle v59 (zip sha256
 12b5efe8577a7fa5aeb840e02dbb0b52e91afe79449dc547ba26cfb60021c9c9, taken from the build machine today
 and hashed here): Thm_APFPaper5_K1_own_record_family_identity_exchange (sha256
 3c4c2275d69c61af8b0da589d4db73af79207c1a91c37de80a999bb8c99d755c), its statement read today, with
 Def_APFPaper5_K1_SourceScoreAndOwnRecord, Def_APFPaper5_K1_SourceCounted and Def_APFPaper5_K1_MarkClass,
 read in full; and that seat's record of the author's "Yes" of 2026-11-22, 10:36 HST.
 Thm_APFPaper1_supportNovel_of_private_record (the pull-back seat, 2026-11-14), whose count form gives
 Part 3. This seat's own Thm_APFPaper6_the_mark_world_meets_K1_on_its_own_records_and_the_turn_is_a_hold
 (2026-11-19), which did the same for the two sides of a mark in the world of 2026-11-20; Parts 1, 2 and 6
 here follow its proofs. This seat's pass 203 forms file for this world, which supplies the cost lemmas.
 NOT CONSULTED: the proofs inside bundle v59's K1 files; Paper 5's Supplement; the codebank.
status: every theorem is said of SUPPLIED data, the world of Def_APFMark_TheWorldOfMarksWithAnythingInside.
 Nothing here is derived from the declared inputs, and the K1 node consumes none. WHICH K1: the ruled
 one, source_own_record_family_meets_all_of_K1_with_identity_exchange, at the bytes of the pull-back seat's
 bundle v59, carried into this tree today byte for byte with nine more of its K1 files. Its only
 hypothesis on the family is the own-record clause, which Part 2 proves. Part 5 gives the earlier node
 too, said of a counted family, which goes through the family cost node. LIMITS CARRIED: the score is a ruling of the author's and so is the exchange (the identity);
 `uses` is `True` in this world, so nothing is said of use; the identification of the score with completed
 physical readouts is K2's and is open; that every combination of sides is held is a FIELD of a context,
 asked and not proved; A2's formal fidelity is NOT CERTIFIED and A2 is not used here.
statement: PART 1. The records a family needs, as the K1 node counts them, are the own places of its
 members; a distinction needs one record; no record is needed by two distinctions. PART 2. The own-record
 clause holds of a family exactly when its distinctions are distinct. PART 3. A distinction is
 support-novel over a family exactly when it is outside it; every family is in capacity. PART 4. A family
 is counted exactly when its distinctions are distinct. PART 5. The ruled K1 node holds of every family
 of distinct distinctions; so does the earlier node, said of a counted family. PART 6. The
 score: a member is party to its own record and to no other; the score is the cost of that record on the
 diagonal and nought off it; the form is a plain weighted sum; and, on any table of the K1 definitions, an
 entry that is not nought takes a record of cost not nought that both are party to. PART 7. The places
 of a context: their distinctions are distinct, counted at one unit a record, and score one on the
 diagonal and nought off it, whatever is drawn inside the marks.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that Paper 5's obligation K1 is discharged.
-/
import Definitions.Def_APFMark_TheWorldOfMarksWithAnythingInside
import Theorems.Thm_APFMark_the_world_of_marks_with_anything_inside_meets_the_declared_forms_whatever_is_drawn_inside_the_marks_when_every_combination_of_sides_is_held
import Theorems.Thm_APFPaper5_K1_own_record_family_identity_exchange
import Theorems.Thm_APFPaper5_K1_identity_exchange
import Theorems.Thm_APFPaper1_supportNovel_of_private_record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFMark.Inside

/-! ## Part 1. What a family needs, as the K1 node counts it -/

/-- The records a family needs, as the K1 node counts them (those every protocol serving the family
maintains), are the own places of its members. -/
theorem what_a_family_needs_as_the_K1_node_counts_it (g : Ctx) (S : Finset (Dist g))
    (a : Fin (g.dims.1 + 1)) :
    a ∈ APFPaper5.K1.sourceNeeds (maint g) (suff g) (uses g) S ↔
      a ∈ S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1)))) := by
  constructor
  · intro h
    obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs g S
    have h1 : a ∈ maint g p := h p hp
    have h2 : a ∈ kept g p := Finset.mem_coe.mp h1
    rw [hk] at h2
    exact h2
  · intro h p hp
    obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp h
    have e : a = placeOf g d := Finset.mem_singleton.mp hrd
    obtain ⟨sigma, hs, hsf, _⟩ := hp d hd
    rw [e]
    exact hs (show placeOf g d ∈ sigma from hsf)

/-- A distinction, held alone, needs one record: that of its own place. -/
theorem a_distinction_needs_the_record_of_its_place_and_no_other (g : Ctx) (d : Dist g)
    (a : Fin (g.dims.1 + 1)) :
    a ∈ APFPaper5.K1.sourceNeeds (maint g) (suff g) (uses g) {d} ↔ a = placeOf g d := by
  rw [what_a_family_needs_as_the_K1_node_counts_it, Finset.singleton_biUnion, Finset.mem_singleton]

/-- No record is needed by two distinctions: nothing in this world is shared. -/
theorem no_record_is_needed_by_two_distinctions (g : Ctx) (d e : Dist g) (a : Fin (g.dims.1 + 1))
    (hd : a ∈ APFPaper5.K1.sourceNeeds (maint g) (suff g) (uses g) {d})
    (he : a ∈ APFPaper5.K1.sourceNeeds (maint g) (suff g) (uses g) {e}) : d = e :=
  two_distinctions_of_one_place_are_one g d e
    (((a_distinction_needs_the_record_of_its_place_and_no_other g d a).mp hd).symm.trans
      ((a_distinction_needs_the_record_of_its_place_and_no_other g e a).mp he))

/-! ## Part 2. The own-record clause -/

/-- In a family of distinct distinctions, the record of a member is not among the records the others
need. -/
theorem the_record_of_a_member_is_not_needed_by_the_others {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Ctx) (dist : ι → Dist g) (hinj : Function.Injective dist) (i : ι) :
    placeOf g (dist i) ∉ APFPaper5.K1.sourceNeeds (maint g) (suff g) (uses g)
      ((Finset.univ.erase i).image dist) := by
  rw [what_a_family_needs_as_the_K1_node_counts_it]
  intro h
  obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp h
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  have e : placeOf g (dist i) = placeOf g (dist s) := Finset.mem_singleton.mp hrd
  exact (Finset.mem_erase.mp hs).1 (hinj (two_distinctions_of_one_place_are_one g _ _ e)).symm

/-- THE OWN-RECORD CLAUSE, PROVED. Each member of a family of distinct distinctions has a record of
its own that costs something: the record of its own place. -/
theorem each_member_of_a_family_of_distinct_distinctions_has_a_paid_record_of_its_own
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ)
    (hw : ∀ a, 0 < w a) (dist : ι → Dist g) (hinj : Function.Injective dist) :
    APFPaper5.K1.SourceHasOwnPaidRecord w (maint g) (suff g) (uses g) dist := by
  intro i
  refine ⟨placeOf g (dist i), hw _, ?_,
    the_record_of_a_member_is_not_needed_by_the_others g dist hinj i⟩
  exact (a_distinction_needs_the_record_of_its_place_and_no_other g (dist i) _).mpr rfl

/-- And only then: where the own-record clause holds, the distinctions of the family are distinct. No
cost of records is asked here. -/
theorem where_each_member_has_a_record_of_its_own_the_distinctions_are_distinct
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ)
    (dist : ι → Dist g)
    (h : APFPaper5.K1.SourceHasOwnPaidRecord w (maint g) (suff g) (uses g) dist) :
    Function.Injective dist := by
  intro i j hij
  by_contra hne
  obtain ⟨a, _, h1, h2⟩ := h i
  have ha : a = placeOf g (dist i) :=
    (a_distinction_needs_the_record_of_its_place_and_no_other g (dist i) a).mp h1
  apply h2
  rw [what_a_family_needs_as_the_K1_node_counts_it]
  refine Finset.mem_biUnion.mpr ⟨dist j, Finset.mem_image.mpr
    ⟨j, Finset.mem_erase.mpr ⟨fun e => hne e.symm, Finset.mem_univ _⟩, rfl⟩, ?_⟩
  rw [ha, hij]
  exact Finset.mem_singleton_self _

/-- The own-record clause holds of a family exactly when its distinctions are distinct. -/
theorem the_own_record_clause_holds_exactly_when_the_distinctions_are_distinct
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ)
    (hw : ∀ a, 0 < w a) (dist : ι → Dist g) :
    APFPaper5.K1.SourceHasOwnPaidRecord w (maint g) (suff g) (uses g) dist ↔
      Function.Injective dist :=
  ⟨where_each_member_has_a_record_of_its_own_the_distinctions_are_distinct g w dist,
    each_member_of_a_family_of_distinct_distinctions_has_a_paid_record_of_its_own g w hw dist⟩

/-! ## Part 3. Support novelty and capacity -/

/-- A distinction outside a family is support-novel over it: it needs a record the family does not
need. -/
theorem a_distinction_outside_a_family_is_support_novel_over_it (g : Ctx) (S : Finset (Dist g))
    (d : Dist g) (hd : d ∉ S) :
    APFPaper1.Source.supportNovel (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S d := by
  refine APFPaper1.Source.supportNovel_of_private_record_count (wholeRes g) (calibration g)
    (maint g) (suff g) (uses g) (kept g) (fun d => {placeOf g d})
    (the_bill_is_the_number_of_records_kept g) (what_is_maintained_is_what_is_kept g)
    (a_sufficient_set_holds_the_record_needed g) S d
    (every_family_has_a_protocol_that_keeps_what_it_needs g S) ?_
  intro hsub
  obtain ⟨e, he, hre⟩ := Finset.mem_biUnion.mp (hsub (Finset.mem_singleton_self _))
  have h : placeOf g d = placeOf g e := Finset.mem_singleton.mp hre
  have hde : d = e := two_distinctions_of_one_place_are_one g d e h
  rw [hde] at hd
  exact hd he

/-- A distinction in a family is not support-novel over it. -/
theorem a_distinction_in_a_family_is_not_support_novel_over_it (g : Ctx) (S : Finset (Dist g))
    (d : Dist g) (hmem : d ∈ S) :
    ¬ APFPaper1.Source.supportNovel (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S d := by
  intro hnov
  obtain ⟨eta, heta, h⟩ := hnov
  obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs g S
  obtain ⟨sigma, hs, hsuff, _⟩ := hp d hmem
  refine h p hp ?_ ⟨sigma, hs, hsuff⟩
  have hcS : APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g)
      (uses g) S = ((S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1))))).card : ℝ) :=
    family_cost_is_the_number_of_records_needed g S
  rw [hcS, the_bill_is_the_number_of_records_kept g p, hk]
  linarith

/-- A distinction is support-novel over a family exactly when it is outside it. -/
theorem a_distinction_is_support_novel_over_a_family_exactly_when_it_is_outside_it (g : Ctx)
    (S : Finset (Dist g)) (d : Dist g) :
    APFPaper1.Source.supportNovel (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S d ↔
      d ∉ S :=
  ⟨fun hnov hmem => a_distinction_in_a_family_is_not_support_novel_over_it g S d hmem hnov,
    a_distinction_outside_a_family_is_support_novel_over_it g S d⟩

/-- Every family of a context is in capacity: some protocol serves it, and it costs no more than the
capacity. -/
theorem every_family_is_in_capacity (g : Ctx) (S : Finset (Dist g)) :
    APFPaper1.Source.familyAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      ((cap g : NNReal) : ℝ) S := by
  obtain ⟨p, _, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs g S
  exact ⟨⟨p, hp⟩, every_family_costs_no_more_than_the_capacity g S⟩

/-! ## Part 4. Counted -/

/-- A family of distinct distinctions of a context is counted on the source data of that context: in
capacity, each member tested and support-novel over the others, and each with a paid record of its
own. -/
theorem every_family_of_distinct_distinctions_is_counted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ) (hw : ∀ a, 0 < w a) (dist : ι → Dist g)
    (hinj : Function.Injective dist) :
    APFPaper5.K1.SourceCounted w (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      (fun _ : Dist g => True) ((cap g : NNReal) : ℝ) dist := by
  refine ⟨⟨every_family_is_in_capacity g _, fun _ => trivial, fun i => ?_⟩,
    each_member_of_a_family_of_distinct_distinctions_has_a_paid_record_of_its_own g w hw dist hinj⟩
  apply a_distinction_outside_a_family_is_support_novel_over_it
  intro h
  obtain ⟨s, hs, e⟩ := Finset.mem_image.mp h
  exact (Finset.mem_erase.mp hs).1 (hinj e)

/-- A family is counted exactly when its distinctions are distinct. -/
theorem a_family_is_counted_exactly_when_its_distinctions_are_distinct
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ)
    (hw : ∀ a, 0 < w a) (dist : ι → Dist g) :
    APFPaper5.K1.SourceCounted w (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
        (fun _ : Dist g => True) ((cap g : NNReal) : ℝ) dist ↔ Function.Injective dist :=
  ⟨fun h => where_each_member_has_a_record_of_its_own_the_distinctions_are_distinct g w dist h.2,
    every_family_of_distinct_distinctions_is_counted g w hw dist⟩

/-! ## Part 5. The K1 node -/

/-- THE RULED K1 NODE, in full, of every family of distinct distinctions of every context: the form
reproduces the score, is bilinear and nondegenerate, and has a faithful nonnegative diagonal; its
orientation part is nought and its ledger form is the form itself. The own-record clause is the node's
only hypothesis on the family, and Part 2 proves it. No bill, no capacity and no support novelty is
used. The score and the exchange are rulings; they are not built here. -/
theorem the_ruled_K1_node_holds_of_every_family_of_distinct_distinctions
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ)
    (hw : ∀ a, 0 < w a) (dist : ι → Dist g) (hinj : Function.Injective dist) :
    APFPaper5.K1.Linearizes (VP := ι → ℝ) (VE := ι → ℝ)
        (fun e p : ι => APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist e p)
        APFPaper5.K1.markClass APFPaper5.K1.markClass
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist)) ∧
      APFPaper5.K1.IsBilinear (VP := ι → ℝ) (VE := ι → ℝ)
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist)) ∧
      APFPaper5.K1.IsNondegenerate (VP := ι → ℝ) (VE := ι → ℝ)
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist)) ∧
      APFPaper5.K1.FaithfulNonnegDiagonal
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist))
        (LinearEquiv.refl ℝ (ι → ℝ)) ∧
      (∀ x y : ι → ℝ,
        APFPaper5.K1.orientationForm
          (APFPaper5.K1.tableForm
            (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist))
          (LinearEquiv.refl ℝ (ι → ℝ)) x y = 0) ∧
      ∀ x y : ι → ℝ,
        APFPaper5.K1.ledgerForm
          (APFPaper5.K1.tableForm
            (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist))
          (LinearEquiv.refl ℝ (ι → ℝ)) x y =
        APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist) x y :=
  APFPaper5.K1.source_own_record_family_meets_all_of_K1_with_identity_exchange w
    (fun a => (hw a).le) (maint g) (suff g) (uses g) dist
    (each_member_of_a_family_of_distinct_distinctions_has_a_paid_record_of_its_own g w hw dist hinj)

/-- The earlier K1 node, said of a counted family, holds of every such family as well. It goes through
the family cost node, by way of Part 4. -/
theorem the_earlier_K1_node_said_of_a_counted_family_holds_of_every_such_family
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ)
    (hw : ∀ a, 0 < w a) (dist : ι → Dist g) (hinj : Function.Injective dist) :
    APFPaper5.K1.Linearizes (VP := ι → ℝ) (VE := ι → ℝ)
        (fun e p : ι => APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist e p)
        APFPaper5.K1.markClass APFPaper5.K1.markClass
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist)) ∧
      APFPaper5.K1.IsBilinear (VP := ι → ℝ) (VE := ι → ℝ)
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist)) ∧
      APFPaper5.K1.IsNondegenerate (VP := ι → ℝ) (VE := ι → ℝ)
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist)) ∧
      APFPaper5.K1.FaithfulNonnegDiagonal
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist))
        (LinearEquiv.refl ℝ (ι → ℝ)) ∧
      (∀ x y : ι → ℝ,
        APFPaper5.K1.orientationForm
          (APFPaper5.K1.tableForm
            (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist))
          (LinearEquiv.refl ℝ (ι → ℝ)) x y = 0) ∧
      ∀ x y : ι → ℝ,
        APFPaper5.K1.ledgerForm
          (APFPaper5.K1.tableForm
            (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist))
          (LinearEquiv.refl ℝ (ι → ℝ)) x y =
        APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist) x y :=
  APFPaper5.K1.source_counted_family_meets_all_of_K1_with_identity_exchange w
    (fun a => (hw a).le) (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
    (fun _ : Dist g => True) ((cap g : NNReal) : ℝ) dist
    (every_family_of_distinct_distinctions_is_counted g w hw dist hinj)

/-- K1's typed conditions from the own-record clause alone. No bill, no capacity and no support
novelty is used: only what is maintained, what is sufficient and what is used. -/
theorem K1s_typed_conditions_hold_from_the_own_record_clause_alone
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ)
    (hw : ∀ a, 0 < w a) (dist : ι → Dist g) (hinj : Function.Injective dist) :
    APFPaper5.K1.IsBilinear (VP := ι → ℝ) (VE := ι → ℝ)
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist)) ∧
      APFPaper5.K1.FaithfulNonnegDiagonal
        (APFPaper5.K1.tableForm
          (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist))
        (LinearEquiv.refl ℝ (ι → ℝ)) :=
  APFPaper5.K1.source_party_score_meets_K1 w (fun a => (hw a).le) (maint g) (suff g) (uses g) dist
    (each_member_of_a_family_of_distinct_distinctions_has_a_paid_record_of_its_own g w hw dist hinj)

/-! ## Part 6. The score, read off -/

/-- A set of members needs exactly the records of its members. -/
theorem a_set_of_members_keeps_the_records_of_its_members {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Ctx) (dist : ι → Dist g) (S : Finset ι) (a : Fin (g.dims.1 + 1)) :
    APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) dist S a = true ↔
      ∃ s ∈ S, a = placeOf g (dist s) := by
  have h0 : APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) dist S a = true ↔
      a ∈ APFPaper5.K1.sourceNeeds (maint g) (suff g) (uses g) (S.image dist) :=
    @decide_eq_true_iff _ (Classical.propDecidable _)
  rw [h0, what_a_family_needs_as_the_K1_node_counts_it]
  constructor
  · intro h
    obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨s, hs, Finset.mem_singleton.mp hrd⟩
  · rintro ⟨s, hs, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨dist s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, Finset.mem_singleton_self _⟩

/-- A member is party to the record of its own place and to no other record. -/
theorem a_member_is_party_to_its_own_record_and_to_no_other {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : Ctx) (dist : ι → Dist g) (i : ι) (a : Fin (g.dims.1 + 1)) :
    APFPaper5.K1.PartyTo (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) dist) i a ↔
      a = placeOf g (dist i) := by
  constructor
  · rintro ⟨S, h1, h2⟩
    obtain ⟨s, hs, e⟩ := (a_set_of_members_keeps_the_records_of_its_members g dist _ a).mp h1
    rcases Finset.mem_insert.mp hs with hsi | hs'
    · rw [e, hsi]
    · have h3 := (a_set_of_members_keeps_the_records_of_its_members g dist S a).mpr ⟨s, hs', e⟩
      rw [h3] at h2
      exact Bool.noConfusion h2
  · intro ha
    refine ⟨∅, (a_set_of_members_keeps_the_records_of_its_members g dist _ a).mpr
      ⟨i, Finset.mem_insert_self i ∅, ha⟩, ?_⟩
    rw [← Bool.not_eq_true]
    intro h
    obtain ⟨s, hs, _⟩ := (a_set_of_members_keeps_the_records_of_its_members g dist ∅ a).mp h
    exact absurd hs (Finset.notMem_empty s)

/-- THE SCORE, READ OFF. For a family of distinct distinctions the K1 score is the cost of the
member's own record on the diagonal and nought off it. -/
theorem the_score_of_a_family_of_distinct_distinctions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ) (dist : ι → Dist g) (hinj : Function.Injective dist)
    (i j : ι) :
    APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist i j =
      if i = j then w (placeOf g (dist i)) else 0 := by
  have hm : ∀ (k : ι) (a : Fin (g.dims.1 + 1)),
      APFPaper5.K1.ind (APFPaper5.K1.partyMark
        (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) dist) k a) =
        if a = placeOf g (dist k) then 1 else 0 := by
    intro k a
    have hp : APFPaper5.K1.partyMark
        (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) dist) k a = true ↔
          a = placeOf g (dist k) :=
      (@decide_eq_true_iff _ (Classical.propDecidable _)).trans
        (a_member_is_party_to_its_own_record_and_to_no_other g dist k a)
    by_cases h : a = placeOf g (dist k)
    · rw [hp.mpr h, if_pos h]
      simp [APFPaper5.K1.ind]
    · have hf : APFPaper5.K1.partyMark
          (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) dist) k a = false := by
        rw [← Bool.not_eq_true]
        exact fun hh => h (hp.mp hh)
      rw [hf, if_neg h]
      simp [APFPaper5.K1.ind]
  show APFPaper5.K1.atomTable w (APFPaper5.K1.partyMark
    (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) dist)) i j = _
  unfold APFPaper5.K1.atomTable
  simp only [hm]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single (placeOf g (dist i))]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a = placeOf g (dist i)
    · have hne : a ≠ placeOf g (dist j) := by
        rw [ha]
        intro e
        exact hij (hinj (two_distinctions_of_one_place_are_one g _ _ e))
      simp [hne]
    · simp [ha]

/-- So the K1 form of a family of distinct distinctions is a plain weighted sum: each member against
itself, at the cost of its own record, and no member against another. -/
theorem the_K1_form_of_a_family_of_distinct_distinctions_is_a_plain_weighted_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Ctx) (w : Fin (g.dims.1 + 1) → ℝ)
    (dist : ι → Dist g) (hinj : Function.Injective dist) (x y : ι → ℝ) :
    APFPaper5.K1.tableForm
        (APFPaper5.K1.sourcePartyScore w (maint g) (suff g) (uses g) dist) x y =
      ∑ i, w (placeOf g (dist i)) * (x i * y i) := by
  unfold APFPaper5.K1.tableForm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [the_score_of_a_family_of_distinct_distinctions g w dist hinj i i, if_pos rfl]
    ring
  · intro j _ hj
    rw [the_score_of_a_family_of_distinct_distinctions g w dist hinj i j,
      if_neg (fun e => hj e.symm)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- On any table of the K1 definitions: an entry that is not nought takes a record, of cost not
nought, that both are party to. Said of the definitions, not of this world. -/
theorem an_entry_that_is_not_nought_takes_a_record_both_are_party_to {ι W : Type*} [Fintype W]
    (w : W → ℝ) (mark : ι → W → Bool) (i j : ι) (h : APFPaper5.K1.atomTable w mark i j ≠ 0) :
    ∃ a, w a ≠ 0 ∧ mark i a = true ∧ mark j a = true := by
  by_contra hne
  apply h
  unfold APFPaper5.K1.atomTable
  apply Finset.sum_eq_zero
  intro a _
  by_cases hi : mark i a = true
  · by_cases hj : mark j a = true
    · by_cases hwa : w a = 0
      · rw [hwa, zero_mul]
      · exact absurd ⟨a, hwa, hi, hj⟩ hne
    · rw [Bool.not_eq_true] at hj
      rw [hj]
      simp [APFPaper5.K1.ind]
  · rw [Bool.not_eq_true] at hi
    rw [hi]
    simp [APFPaper5.K1.ind]

/-! ## Part 7. The places of a context -/

/-- The distinctions of the places of a context are distinct. -/
theorem the_distinctions_of_the_places_are_distinct (g : Ctx) : Function.Injective (dd g) := by
  intro i j h
  have h2 : placeOf g (dd g i) = placeOf g (dd g j) := congrArg (placeOf g) h
  rw [the_distinction_of_a_place_has_that_place, the_distinction_of_a_place_has_that_place] at h2
  exact h2

/-- The distinctions of all the places of a context are a counted family, at one unit a record, which
is what the bill of this world charges. -/
theorem the_distinctions_of_all_the_places_are_a_counted_family (g : Ctx) :
    APFPaper5.K1.SourceCounted (fun _ : Fin (g.dims.1 + 1) => (1 : ℝ)) (wholeRes g) (calibration g)
      (maint g) (suff g) (uses g) (fun _ : Dist g => True) ((cap g : NNReal) : ℝ) (dd g) :=
  every_family_of_distinct_distinctions_is_counted g (fun _ => 1) (fun _ => one_pos) (dd g)
    (the_distinctions_of_the_places_are_distinct g)

/-- The score of the places of a context, at one unit a record: one on the diagonal and nought off
it, whatever is drawn inside the marks. -/
theorem the_score_of_the_places_of_a_context (g : Ctx) (i j : Fin (g.dims.1 + 1)) :
    APFPaper5.K1.sourcePartyScore (fun _ : Fin (g.dims.1 + 1) => (1 : ℝ)) (maint g) (suff g)
        (uses g) (dd g) i j = if i = j then 1 else 0 :=
  the_score_of_a_family_of_distinct_distinctions g (fun _ => 1) (dd g)
    (the_distinctions_of_the_places_are_distinct g) i j

/-- The record a place's distinction is party to is the record of that place. -/
theorem the_distinction_of_a_place_is_party_to_the_record_of_that_place_and_to_no_other (g : Ctx)
    (i a : Fin (g.dims.1 + 1)) :
    APFPaper5.K1.PartyTo (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) (dd g)) i a ↔
      a = i := by
  rw [a_member_is_party_to_its_own_record_and_to_no_other,
    the_distinction_of_a_place_has_that_place]

end APFMark.Inside
