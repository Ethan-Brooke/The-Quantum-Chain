/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_the_moving_world_meets_every_sentence_of_B06_but_the_last_so_the_last_does_not_follow_from_the_others
title: The moving world meets every sentence of B06 but the last
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 16:02 Pacific: "Yes", to "Shall I take B06's form next?". FOUNDATION_INPUTS revision
 2026-12-21.1, B06 current_wording, its terms, and its amendment_20261120. The author's calls 13 to 22 of 2026-11-27;
 R3 and call C of 2026-11-28; the second audit report of 2026-11-28, Task C; record 234. Rows of the reduced B06.
status: PROVED (standard axioms) of the supplied world of Thm_APFB06_moving_world.
statement: in words. A world of two distinctions with a record each, and one free step that moves both sides.
 1. It meets sentences 1 to 9.
 2. The last sentence fails there: after both records are kept, the free step turns one of the two over.
 So the last sentence does not follow from the others.
note: a consistency and independence check on supplied data.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFB06_B06_sentence_by_sentence_what_it_gives_how_it_stands_to_the_form_certified_on_27_November_and_when_the_readings_of_its_last_sentence_agree
import Theorems.Thm_APFB06_moving_world

set_option autoImplicit false

namespace APFB06.SentenceBySentence.MovingWorld
open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1 APFB06.MovingWorld

/-- What each fragment keeps: its record, and the free fragment none. -/
local notation "keptFrag" => (fun (_ _ _ : Unit) (f : Option Rc) => Option.elim f (∅ : Finset Rc) (fun r => (singleton r : Finset Rc)))
/-- The tasks of this world. -/
local notation "Tk" => Task (K ()) (physicalDomain (K ()) (Delta ()) (hresp ()))
/-- A task as its distinction. -/
local notation "dist" => (taskEquiv (K ()) (Delta ()) (hresp ()))

theorem kept_is_what_the_fragments_keep : ∀ {g h : Unit} (w : Word Frag g h),
    kept g ⟨h, w⟩ = keptByFragments (Rec := fun _ => Rc) keptFrag g w
  | _, _, Word.nil _ => by
      ext r
      rw [mem_kept]
      simp [labels, keptByFragments]
  | _, _, Word.cons f w => by
      have ih := kept_is_what_the_fragments_keep w
      ext r
      have hr : r ∈ keptByFragments (Rec := fun _ => Rc) keptFrag () w ↔ some r ∈ labels w := by
        rw [← mem_kept () ⟨_, w⟩ r]
        exact ih ▸ Iff.rfl
      rw [mem_kept]
      show some r ∈ f :: labels w ↔ r ∈ keptFrag () () () f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag () w
      rw [Finset.mem_union, hr, List.mem_cons]
      cases f with
      | none => simp
      | some a => simp

theorem keeps_iff (p : Pr ()) (r : Rc) :
    r ∈ SentenceBySentence.keptByProtocol (Record := fun _ => Rc) protocols keptFrag () p ↔ r ∈ keptP p := by
  show r ∈ (↑(keptByFragments (Rec := fun _ => Rc) keptFrag () p.val.2) : Set Rc) ↔ _
  rw [← kept_is_what_the_fragments_keep p.val.2]
  exact Finset.mem_coe

theorem draws_iff (p : Pr ()) (t : Tk) :
    Draws (SentenceBySentence.keptByProtocol (Record := fun _ => Rc) protocols keptFrag ())
      (fun p s t => suff () p s (dist t)) (fun p t s => uses () p (dist t) s) p t ↔ recOf (dist t) ∈ keptP p := by
  constructor
  · rintro ⟨s, hs, h, -⟩
    exact (keeps_iff p _).1 (hs h)
  · intro h
    exact ⟨_, fun _ ha => ha, (keeps_iff p _).2 h, trivial⟩

theorem recOf_injective (d e : Dist) (h : recOf d = recOf e) : d = e := by
  rcases d with ⟨d, rfl | rfl⟩ <;> rcases e with ⟨e, rfl | rfl⟩
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

theorem some_task_has_the_record (r : Rc) : ∃ t : Tk, recOf (dist t) = r := by
  cases r
  · exact ⟨(taskEquiv (K ()) (Delta ()) (hresp ())).symm dAd, by
      show recOf (taskEquiv _ _ _ ((taskEquiv _ _ _).symm dAd)) = _
      rw [Equiv.apply_symm_apply]; rfl⟩
  · exact ⟨(taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd, by
      show recOf (taskEquiv _ _ _ ((taskEquiv _ _ _).symm dRd)) = _
      rw [Equiv.apply_symm_apply]; rfl⟩

theorem every_family_is_drawn_alone (S : Finset Tk) : ∃ q : Pr (),
    DrawsExactly (SentenceBySentence.keptByProtocol (Record := fun _ => Rc) protocols keptFrag ())
      (fun p s t => suff () p s (dist t)) (fun p t s => uses () p (dist t) s) (fun _ => True) q S := by
  classical
  refine ⟨pOf (S.image fun t => recOf (dist t)).toList, fun t ht => ?_, fun t _ h => ?_⟩
  · refine (draws_iff _ t).2 ?_
    rw [keptP_pOf, Finset.toList_toFinset]
    exact Finset.mem_image_of_mem (fun t => recOf (dist t)) ht
  · have h := (draws_iff _ t).1 h
    rw [keptP_pOf, Finset.toList_toFinset] at h
    obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h
    have e' : dist u = dist t := recOf_injective _ _ e
    rwa [← (taskEquiv (K ()) (Delta ()) (hresp ())).injective e']

/-- This world meets every sentence of B06 but the last, whatever its free fragment does. -/
theorem meets_sentences_1_to_9 :
    Sentences1To9 (Record := fun _ => Rc) step resource calibration MovingWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maint g) (fun p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s))
      actualJointR keptFrag (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
      (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) (fun _ _ => True) (fun _ => 1) := by
  have all : ∀ t : Tk, recOf (dist t) ∈ keptP pAR := fun t => Finset.mem_coe.1 (all_in_pAR _)
  have both : ∀ t : Tk, t ∈ alignR.carried := fun t => by
    refine Finset.mem_map.2 ⟨dist t, ?_, Equiv.symm_apply_apply _ t⟩
    rcases h : dist t with ⟨d, rfl | rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨o, ho, hne, hcost, p, hp, hx⟩ := world_B06
  obtain rfl : o = ⟨(), alignR⟩ := ho
  have hJ : pAR ∈ extensionalJoint (maint ())
      (fun p s t => suff () p s (taskEquiv (K ()) (Delta ()) (hresp ()) t))
      (fun p t s => uses () p (taskEquiv (K ()) (Delta ()) (hresp ()) t) s) alignR.carried :=
    fun t _ => ⟨maint () pAR, fun _ hr => hr, all_in_pAR _, trivial⟩
  refine ⟨⟨⟨(), alignR⟩, pAR, ⟨rfl, hne, hcost, hJ, (true, true), wAR_in⟩,
    ⟨fun t _ => (draws_iff pAR t).2 (all t), fun t _ _ => both t⟩, fun S _ => every_family_is_drawn_alone S⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩
    refine ⟨fun t => {recOf (dist t)}, fun p t => (draws_iff p t).trans ?_⟩
    rw [Set.singleton_subset_iff]
    exact (keeps_iff p _).symm
  · rintro ⟨⟩ p r hr
    obtain ⟨t, rfl⟩ := some_task_has_the_record r
    refine ⟨{t}, Finset.singleton_nonempty t, fun _ _ => trivial, ?_, fun q hq => ?_⟩
    · exact (serves_one_iff p t).2 ((draws_iff p t).2 ((keeps_iff p _).1 hr))
    · exact (keeps_iff q _).2 ((draws_iff q t).1 ((serves_one_iff q t).1 hq))
  · rintro ⟨⟩
    refine ⟨one_pos, fun w => ?_⟩
    rw [← kept_is_what_the_fragments_keep w.2, one_mul]
    exact NNReal.coe_natCast _
  · rintro ⟨⟩
    exact every_family_is_drawn_alone ∅

/-- **The last sentence is independent of the others.** The moving world meets sentences 1 to 9, and its free fragment
turns over a side whose record an earlier process kept. -/
theorem the_last_sentence_fails_in_the_moving_world :
    ¬ Sentence10 (Record := fun _ => Rc) step resource calibration MovingWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols keptFrag
      (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
      (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) := by
  intro h
  have e : dist ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd) = dRd := Equiv.apply_symm_apply _ _
  have hd : Draws (SentenceBySentence.keptByProtocol (Record := fun _ => Rc) protocols keptFrag ())
      (fun p s t => suff () p s (dist t)) (fun p t s => uses () p (dist t) s) pAR
      ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd) := (draws_iff _ _).2 (Finset.mem_coe.1 (all_in_pAR _))
  have h := h () pAR.val.2 hold.2 (true, true) (true, true) (true, false)
    ⟨(true, true), ⟨rfl, rfl⟩, (true, true), ⟨rfl, rfl⟩, rfl⟩
    (by rw [← kept_is_what_the_fragments_keep hold.2]; decide) ((hold_acts _ _).2 rfl)
    ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd) ⟨⟨pAR, hd⟩, fun a ha => ha pAR hd⟩
  have v : ∀ z : St, ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd).1 (APFB01.physicalClass (K ()) z) = z.2 :=
    fun z => congrArg (fun d : Dist => d.val z) e
  exact Bool.noConfusion (((v (true, false)).symm.trans h).trans (v (true, true)))

end APFB06.SentenceBySentence.MovingWorld
