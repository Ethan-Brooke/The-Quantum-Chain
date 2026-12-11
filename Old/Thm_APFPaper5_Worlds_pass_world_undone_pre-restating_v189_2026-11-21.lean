/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_pass_world_undone
title: "Every admitted move can be undone from where it lands" does not follow from the eight declared forms; in the pass world it holds exactly when the pass can be taken again where it lands, and the undo cannot be made from the context the mark left
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_PassWorld, Def_APFPaper5_Worlds_PassWorld_Move). The author's
 ruling of 2026-11-14 16:52 HST and question "Does this fall from the 8? What conditions are needed"
 (RULING_loses_nothing_across_contexts_2026-11-14). Codebank apf/core.py, check_L_irr (irreversibility as
 limited access: what is committed across two interfaces cannot be freed by an operation at one of them;
 every state stays admissible). The declared forms of FOUNDATION_INPUTS.json B01 to B07b are proved of the
 data in Thm_APFPaper5_Worlds_pass_world_eight and used here.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
statement: (passMove_one_outcome, passMove_erases_nothing) in both settings the pass has one outcome and
 erases nothing. (passMove_goes_on_with_the_way_back, passMove_undone_with_the_way_back) with the way back
 it can be taken again where it lands, so by Thm_APFPaper5_K3_undone_where_it_lands every pass is undone.
 (passMove_does_not_go_on_without_it, passMove_not_undone_without_it) without the way back it cannot be
 taken again where it lands and is not undone. (eight_hold_and_not_undone) the eight declared forms hold
 in that setting. (departed_context_cannot_bring_it_back, pass_not_undone_from_where_it_left) in both
 settings, once the mark has left a context no word that starts at that context changes the state.
 (undone_only_from_where_it_lands) so with the way back the pass is undone from where it landed and by no
 word from where it left.
reading: the reading adopted at 16:52 HST is independent of the eight declared forms. Of the three
 conditions that give it, the one the two settings differ in is that the move can be taken again where it
 lands. The undo is made at the context where the mark landed and cannot be made at the context it left,
 which is the shape of the codebank's L_irr.
not_claimed: that L_irr is derived here, or that this world is the witness of that check; that the reading
 holds physically; that the eight declared forms fail to give the other two conditions in general (for
 "erases nothing" see World U of pass 20 and World M of pass 41).
-/
import Definitions.Def_APFPaper5_Worlds_PassWorld_Move
import Theorems.Thm_APFPaper5_Worlds_pass_world_passing
import Theorems.Thm_APFPaper5_K3_undone_where_it_lands

set_option autoImplicit false
open APFPaper1.Continuation APFPaper5.K3

namespace APFPaper5.Worlds.PassWorld

theorem other_injective (g h : Ctx) (e : other g = other h) : g = h := by
  cases g <;> cases h <;> first | rfl | exact absurd e (by decide)

theorem passMove_one_outcome (ret : Bool) : OneOutcome (passMove ret) :=
  fun _ _ _ h1 h2 => h1.2.trans h2.2.symm

theorem passMove_erases_nothing (ret : Bool) : ErasesNothing (passMove ret) := by
  intro u u' v h1 h2
  have e : (other u.1, flip u.2) = (other u'.1, flip u'.2) := h1.2.symm.trans h2.2
  have e1 : u.1 = u'.1 := other_injective _ _ (congrArg Prod.fst e)
  have e2 : flip u.2 = flip u'.2 := congrArg Prod.snd e
  have e3 : u.2 = u'.2 := by
    rw [← flip_flip u.2, ← flip_flip u'.2, e2]
  exact Prod.ext e1 e3

theorem passMove_goes_on_with_the_way_back : GoesOn (passMove true) := by
  intro u v h
  refine ⟨(other v.1, flip v.2), ?_, rfl⟩
  rw [h.2]
  exact (pass_is_undone_with_the_way_back u.1 u.2 h.1).1

theorem passMove_undone_with_the_way_back : UndoneWhereItLands (passMove true) := by
  have hF : Finite Ctx := Finite.of_surjective (fun b : Bool => cond b Ctx.A Ctx.B) (by
    intro c
    cases c
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)
  exact undone_of_erases_nothing_and_goes_on (passMove true) (passMove_one_outcome true)
    (passMove_erases_nothing true) passMove_goes_on_with_the_way_back

theorem occupant_passes (ret : Bool) : passMove ret (Ctx.A, occ Ctx.A) (Ctx.B, occ Ctx.B) :=
  ⟨(pass_admitted_iff ret Ctx.A (occ Ctx.A)).mpr ⟨rfl, rfl, fun h => absurd h (by decide)⟩, rfl⟩

theorem no_pass_from_B_without_the_way_back (x : G) (w : Ctx × G) :
    ¬ passMove false (Ctx.B, x) w :=
  fun h => return_pass_not_admitted x h.1

theorem passMove_does_not_go_on_without_it : ¬ GoesOn (passMove false) := by
  intro h
  obtain ⟨w, hw⟩ := h _ _ (occupant_passes false)
  exact no_pass_from_B_without_the_way_back _ w hw

theorem passMove_not_undone_without_it : ¬ UndoneWhereItLands (passMove false) := by
  intro h
  have hback := h _ _ (occupant_passes false)
  rcases Relation.ReflTransGen.cases_head hback with e | ⟨c, hc, _⟩
  · exact absurd (congrArg Prod.fst e) (by decide)
  · exact no_pass_from_B_without_the_way_back _ c hc

theorem eight_hold_and_not_undone :
    EightHold false {⟨Ctx.A, align false Ctx.A⟩} ∧ ¬ UndoneWhereItLands (passMove false) :=
  ⟨eight_hold false Ctx.A, passMove_not_undone_without_it⟩

theorem departed_context_cannot_bring_it_back (ret : Bool) {g h : Ctx} (w : Word Frag g h)
    (x y : G) (hx : here g x = false) (hrun : Executes (step ret) w x y) : y = x := by
  induction w generalizing x with
  | nil g => exact hrun.symm
  | cons f w ih =>
    obtain ⟨y', ⟨hr, hy'⟩, hrest⟩ := hrun
    cases f
    · have h1 : here _ x = true := hr.2
      rw [hx] at h1
      exact Bool.noConfusion h1
    · have hgk := hr.1
      subst hgk
      have e : y' = x := hy'
      rw [← e]
      exact ih y' (by rw [e]; exact hx) hrest
    · have h1 : here _ x = true := hr.2.1
      rw [hx] at h1
      exact Bool.noConfusion h1

theorem pass_not_undone_from_where_it_left (ret : Bool) (g : Ctx) (x : G)
    (hx : K ret g x (wPass g)) (h : Ctx) (w : Word Frag g h) (y : G)
    (hrun : Executes (step ret) w (flip x) y) : y ≠ x := by
  have h1 : here g x = true := ((pass_admitted_iff ret g x).mp hx).1
  have h2 : here g (flip x) = false := (mark_arrives g x h1).1
  rw [departed_context_cannot_bring_it_back ret w (flip x) y h2 hrun]
  intro e
  have h' : (!x.1) = x.1 := congrArg Prod.fst e
  cases hx1 : x.1 <;> rw [hx1] at h' <;> exact absurd h' (by decide)

theorem undone_only_from_where_it_lands (g : Ctx) (x : G) (hx : K true g x (wPass g)) :
    (K true (other g) (flip x) (wPass (other g)) ∧
        Executes (step true) (wPass (other g)).2 (flip x) x) ∧
      ∀ (h : Ctx) (w : Word Frag g h) (y : G), Executes (step true) w (flip x) y → y ≠ x :=
  ⟨pass_is_undone_with_the_way_back g x hx,
    fun h w y hrun => pass_not_undone_from_where_it_left true g x hx h w y hrun⟩

end APFPaper5.Worlds.PassWorld
