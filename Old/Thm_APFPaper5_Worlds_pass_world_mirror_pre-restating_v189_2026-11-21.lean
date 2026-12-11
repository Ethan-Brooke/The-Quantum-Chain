/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_pass_world_mirror
title: In the pass world, "the same records whichever way it is read" does not make the pass repeatable; "places read alike admit the same words" does, and it holds exactly when the way back is there
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_PassWorld, Def_APFPaper5_Worlds_PassWorld_Move,
 Def_APFPaper5_Worlds_PassWorld_Mirror). The author's "Proceed" of 2026-11-14 17:01 HST on the test of the
 ruling of 2026-11-13 23:32 HST (RULING_reading_is_an_action), typed in pass 36 as: the ledger's two record
 relations do not depend on the reading (APFPaper1.Source.familyCost_other_reading). "Told apart"
 (2026-11-14 03:12 HST, APFB02.ToldApart). The declared forms of FOUNDATION_INPUTS.json B01 to B07b are
 proved of the data in Thm_APFPaper5_Worlds_pass_world_eight and used here.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
statement: THE RULING AS TYPED. (mark_at_B_is_mark_at_A_read_the_other_way, mark_needs_the_same_record,
 mark_same_sufficiency, mark_costs_the_same_at_both) "the mark is here" at B is "the mark is here" at A read
 the other way, and in both settings it needs the same record, has the same sufficient record sets and
 costs the same at the two contexts. (records_reading_does_not_give_going_on) all of that, the eight
 declared forms and "told apart" at each context hold in the setting without the way back, where the pass
 cannot be taken again where it lands.
 THE FURTHER SENTENCE. (read_alike_iff_mirror) the other context reads a place as this context reads
 (g, x) exactly at (other g, flip x). (keptW_mirrorW, mirror_bills_the_same) a word with the contexts
 renamed keeps the same records and bills the same. (executes_mirror, admitted_either_way_with_the_way_back)
 with the way back, a word admitted at a place is admitted, renamed, at the place read alike.
 (not_admitted_either_way_without_it) without it, not. (admittedEitherWay_iff) so the sentence holds
 exactly when the way back is there. (passMove_is_reading, mirrorPlace_injective,
 passMove_admitted_under_reading, passMove_undone_of_either_way) under the sentence the pass is a one to
 one re-reading with admission unchanged, so by Thm_APFPaper5_K3_undone_of_reading it is undone.
 (either_way_iff_undone) in this world the sentence holds exactly when every pass is undone.
 WHERE THE POOL IS HELD. (passMove_undone_where_pool_held, where_pool_held_iff_undone) the sentence is
 needed only of places where the pool is held, and in that weaker form it still holds exactly when every
 pass is undone.
reading: the ruling as typed speaks of records and cost. It gives the budget half of "can be taken again"
 here (the renamed word bills the same) and not the other half (that it runs). The further sentence gives
 that half, and is no stronger than needed in this world.
bearing: the sentence compares what two contexts read. Codebank apf/base_fiber_allocation.py,
 check_T_gauge_connection_is_gauge_variant_convention_P, registers as an adopted premise that the substrate
 carries no identification of frames across interfaces. Here the comparison is used only where the shared
 record is held. That the shared record is what carries the comparison is this seat's remark, not a result.
not_claimed: that the further sentence is the author's; that it follows from the declared inputs (it fails
 in a world that meets them); that B01's declared form, which compares states of one context, says
 anything about two.
-/
import Definitions.Def_APFPaper5_Worlds_PassWorld_Mirror
import Theorems.Thm_APFPaper5_Worlds_pass_world_undone
import Theorems.Thm_APFPaper5_K3_undone_of_reading

set_option autoImplicit false
open APFPaper1.Continuation APFPaper5.K3

namespace APFPaper5.Worlds.PassWorld

/-! ### The ruling as typed: records and cost do not depend on the reading -/

theorem mark_at_B_is_mark_at_A_read_the_other_way (x : G) :
    here Ctx.B x = !(here Ctx.A x) := rfl

theorem mark_needs_the_same_record : need (dMd Ctx.A) = need (dMd Ctx.B) := rfl

theorem mark_same_sufficiency (p : Proto Ctx.A) (q : Proto Ctx.B) (sigma : Set Rec) :
    suff Ctx.A p sigma (dMd Ctx.A) ↔ suff Ctx.B q sigma (dMd Ctx.B) := Iff.rfl

theorem mark_costs_the_same_at_both :
    APFPaper1.Source.familyCost (wholeRes Ctx.A) (calibration Ctx.A) (maint Ctx.A) (suff Ctx.A)
        (uses Ctx.A) {dMd Ctx.A}
      = APFPaper1.Source.familyCost (wholeRes Ctx.B) (calibration Ctx.B) (maint Ctx.B)
        (suff Ctx.B) (uses Ctx.B) {dMd Ctx.B} := by
  rw [cost_eq_card, cost_eq_card, Finset.singleton_biUnion, Finset.singleton_biUnion, card_need,
    card_need]

theorem records_reading_does_not_give_going_on :
    need (dMd Ctx.A) = need (dMd Ctx.B) ∧
      (∀ (p : Proto Ctx.A) (q : Proto Ctx.B) (sigma : Set Rec),
        suff Ctx.A p sigma (dMd Ctx.A) ↔ suff Ctx.B q sigma (dMd Ctx.B)) ∧
      EightHold false {⟨Ctx.A, align false Ctx.A⟩} ∧
      (∀ g : Ctx, APFB02.ToldApart (K false g) (fun (d : Dist g) (x : G) => d.val x)) ∧
      ¬ GoesOn (passMove false) :=
  ⟨mark_needs_the_same_record, mark_same_sufficiency, eight_hold false Ctx.A,
    fun g => told_apart false g, passMove_does_not_go_on_without_it⟩

/-! ### The further sentence: places read alike admit the same words -/

theorem here_mirror (g : Ctx) (x : G) : here (other g) (flip x) = here g x := by
  rw [here_other, flip_moves_the_mark, Bool.not_not]

theorem read_alike_iff_mirror (g : Ctx) (x y : G) :
    (here (other g) y = here g x ∧ y.2 = x.2) ↔ y = flip x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact here_inj (other g) y (flip x) (h1.trans (here_mirror g x).symm) h2
  · intro e
    rw [e]
    exact ⟨here_mirror g x, rfl⟩

theorem keptW_mirrorW {g h : Ctx} (w : Word Frag g h) : keptW (mirrorW w) = keptW w := by
  induction w with
  | nil g => rfl
  | cons f w ih =>
    show fragRec f ∪ keptW (mirrorW w) = fragRec f ∪ keptW w
    rw [ih]

theorem mirror_bills_the_same (g : Ctx) (w : WordFrom Frag g) :
    calibration (other g) (resource (other g) (mirror g w)) = calibration g (resource g w) := by
  show ((keptW (mirrorW w.2)).card : NNReal) = ((keptW w.2).card : NNReal)
  rw [keptW_mirrorW]

theorem act_flip (f : Fr) (x : G) : act f (flip x) = flip (act f x) := by
  cases f <;> rfl

theorem runs_mirror (g h : Ctx) (f : Fr) (x : G) (hr : runs true g h f x) :
    runs true (other g) (other h) f (flip x) := by
  cases f
  · exact ⟨congrArg other hr.1, (here_mirror g x).trans hr.2⟩
  · exact ⟨congrArg other hr.1, hr.2⟩
  · exact ⟨fun e => hr.1 (other_injective g h e), (here_mirror g x).trans hr.2.1, hr.2.2.1,
      fun _ => rfl⟩

theorem executes_mirror {g h : Ctx} (w : Word Frag g h) (x y : G)
    (hrun : Executes (step true) w x y) :
    Executes (step true) (mirrorW w) (flip x) (flip y) := by
  induction w generalizing x with
  | nil g => exact congrArg flip hrun
  | cons f w ih =>
    obtain ⟨y', ⟨hr, hy'⟩, hrest⟩ := hrun
    refine ⟨flip y', ⟨runs_mirror _ _ f x hr, ?_⟩, ih y' hrest⟩
    rw [hy', act_flip]

theorem admitted_either_way_with_the_way_back : AdmittedEitherWay true := by
  rintro g x w ⟨⟨y, hy⟩, _⟩
  exact ⟨⟨flip y, executes_mirror w.2 x y hy⟩, budget _ _⟩

theorem mirror_wPass (g : Ctx) : mirror g (wPass g) = wPass (other g) := rfl

theorem not_admitted_either_way_without_it : ¬ AdmittedEitherWay false := by
  intro h
  have h1 : K false Ctx.A (occ Ctx.A) (wPass Ctx.A) :=
    (pass_admitted_iff false Ctx.A (occ Ctx.A)).mpr ⟨rfl, rfl, fun e => absurd e (by decide)⟩
  have h2 := h Ctx.A (occ Ctx.A) (wPass Ctx.A) h1
  rw [mirror_wPass] at h2
  exact return_pass_not_admitted _ h2

theorem admittedEitherWay_iff (ret : Bool) : AdmittedEitherWay ret ↔ ret = true := by
  cases ret
  · exact ⟨fun h => absurd h not_admitted_either_way_without_it, fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => admitted_either_way_with_the_way_back⟩

theorem passMove_is_reading (ret : Bool) : MoveIsReading (passMove ret) mirrorPlace :=
  fun _ _ h => h.2

theorem mirrorPlace_injective : Function.Injective mirrorPlace := by
  intro u u' e
  have e1 : u.1 = u'.1 := other_injective _ _ (congrArg Prod.fst e)
  have e2 : flip u.2 = flip u'.2 := congrArg Prod.snd e
  have e3 : u.2 = u'.2 := by
    rw [← flip_flip u.2, ← flip_flip u'.2, e2]
  exact Prod.ext e1 e3

theorem passMove_admitted_under_reading (ret : Bool) (h : AdmittedEitherWay ret) :
    AdmittedUnderReading (passMove ret) mirrorPlace := by
  intro u v huv
  refine ⟨?_, by rw [huv.2]; rfl⟩
  have h1 := h u.1 u.2 (wPass u.1) huv.1
  rw [mirror_wPass] at h1
  exact h1

theorem passMove_undone_of_either_way (ret : Bool) (h : AdmittedEitherWay ret) :
    UndoneWhereItLands (passMove ret) := by
  have hF : Finite Ctx := Finite.of_surjective (fun b : Bool => cond b Ctx.A Ctx.B) (by
    intro c
    cases c
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)
  exact undone_of_reading (passMove ret) mirrorPlace mirrorPlace_injective (passMove_is_reading ret)
    (passMove_admitted_under_reading ret h)

theorem either_way_iff_undone (ret : Bool) :
    AdmittedEitherWay ret ↔ UndoneWhereItLands (passMove ret) := by
  cases ret
  · exact ⟨fun h => absurd h not_admitted_either_way_without_it,
      fun h => absurd h passMove_not_undone_without_it⟩
  · exact ⟨passMove_undone_of_either_way true, fun _ => admitted_either_way_with_the_way_back⟩

/-! ### The sentence is needed only where the pool is held -/

theorem either_way_where_pool_held_of_either_way (ret : Bool) (h : AdmittedEitherWay ret) :
    AdmittedEitherWayWherePoolHeld ret :=
  fun g x w _ hK => h g x w hK

theorem not_either_way_where_pool_held_without_it : ¬ AdmittedEitherWayWherePoolHeld false := by
  intro h
  have h1 : K false Ctx.A (occ Ctx.A) (wPass Ctx.A) :=
    (pass_admitted_iff false Ctx.A (occ Ctx.A)).mpr ⟨rfl, rfl, fun e => absurd e (by decide)⟩
  have h2 := h Ctx.A (occ Ctx.A) (wPass Ctx.A) rfl h1
  rw [mirror_wPass] at h2
  exact return_pass_not_admitted _ h2

theorem passMove_admitted_under_reading_where_pool_held (ret : Bool)
    (h : AdmittedEitherWayWherePoolHeld ret) :
    AdmittedUnderReading (passMove ret) mirrorPlace := by
  intro u v huv
  refine ⟨?_, by rw [huv.2]; rfl⟩
  have hpool : u.2.2 = true := ((pass_admitted_iff ret u.1 u.2).mp huv.1).2.1
  have h1 := h u.1 u.2 (wPass u.1) hpool huv.1
  rw [mirror_wPass] at h1
  exact h1

theorem passMove_undone_where_pool_held (ret : Bool) (h : AdmittedEitherWayWherePoolHeld ret) :
    UndoneWhereItLands (passMove ret) := by
  have hF : Finite Ctx := Finite.of_surjective (fun b : Bool => cond b Ctx.A Ctx.B) (by
    intro c
    cases c
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)
  exact undone_of_reading (passMove ret) mirrorPlace mirrorPlace_injective (passMove_is_reading ret)
    (passMove_admitted_under_reading_where_pool_held ret h)

theorem where_pool_held_iff_undone (ret : Bool) :
    AdmittedEitherWayWherePoolHeld ret ↔ UndoneWhereItLands (passMove ret) := by
  cases ret
  · exact ⟨fun h => absurd h not_either_way_where_pool_held_without_it,
      fun h => absurd h passMove_not_undone_without_it⟩
  · exact ⟨passMove_undone_where_pool_held true, fun _ =>
      either_way_where_pool_held_of_either_way true admitted_either_way_with_the_way_back⟩

end APFPaper5.Worlds.PassWorld
