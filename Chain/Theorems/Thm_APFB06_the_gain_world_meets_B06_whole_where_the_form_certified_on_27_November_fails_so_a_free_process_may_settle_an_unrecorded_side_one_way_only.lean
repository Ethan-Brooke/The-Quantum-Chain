/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_the_gain_world_meets_B06_whole_where_the_form_certified_on_27_November_fails_so_a_free_process_may_settle_an_unrecorded_side_one_way_only
title: The gain world meets B06 whole, where the form certified on 27 November fails
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 16:02 Pacific: "Yes", to "Shall I take B06's form next?". FOUNDATION_INPUTS revision
 2026-12-21.1, B06 current_wording, its terms, and its amendment_20261120. The author's calls 13 to 22 of 2026-11-27;
 R3 and call C of 2026-11-28; the second audit report of 2026-11-28, Task C; record 234. Rows of the reduced B06.
status: PROVED (standard axioms) of the supplied world of Thm_APFB06_gain_world.
statement: in words. A world of two distinctions with a record each, and one free step that turns the second on.
 1. It meets every sentence of B06. Once the second distinction's record is kept it reads true, and there the free step
    changes nothing.
 2. The form certified on 27 November, with its last sentence read wide, fails there: the free step turns the second
    distinction on where it was not recorded, and nothing undoes it.
 So the two forms differ, and B06 as worded lets a process that keeps no record settle an unrecorded side one way only.
note: The inputs file's independence record says the last sentence fails in this world. That is so of the wide reading. It
 is not so of the reading ruled on 28 November. A free process is not said to be a hold: the basement's sentence on holds
 asks of a hold a reverse that is itself a hold, and this free step has none.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFB06_B06_sentence_by_sentence_what_it_gives_how_it_stands_to_the_form_certified_on_27_November_and_when_the_readings_of_its_last_sentence_agree
import Theorems.Thm_APFB06_gain_world

set_option autoImplicit false

namespace APFB06.SentenceBySentence.GainWorld
open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1 APFB06.GainWorld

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
    Sentences1To9 (Record := fun _ => Rc) step resource calibration GainWorld.C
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

/-- A word that keeps rr leaves dR reading true, and every later fragment keeps it so. -/
theorem after_its_record_dR_reads_true : ∀ (l : List (Option Rc)) (x : St),
    (some Rc.rr ∈ l → (∀ y, Executes step (wordOf () l) x y → y.2 = true)) ∧
      (x.2 = true → ∀ y, Executes step (wordOf () l) x y → y.2 = true)
  | [], x => ⟨fun h => absurd h (by simp), fun h y hy => by
      have e : x = y := hy
      rw [← e]; exact h⟩
  | f :: l, x => by
      have ih := fun z => after_its_record_dR_reads_true l z
      have next : x.2 = true → ∀ y, Executes step (wordOf () (f :: l)) x y → y.2 = true := by
        rintro h y ⟨z, ⟨-, hz⟩, hy⟩
        refine (ih z).2 ?_ y hy
        subst hz
        cases f with
        | none => rfl
        | some a => exact h
      refine ⟨fun h y hyw => ?_, next⟩
      obtain ⟨z, ⟨hr, hz⟩, hy⟩ := hyw
      rcases List.mem_cons.1 h with e | h
      · subst e
        exact next hr y ⟨z, ⟨hr, hz⟩, hy⟩
      · exact (ih z).1 h y hy

theorem every_word_is_of_a_list : ∀ {g h : Unit} (w : Word Frag g h), ∃ l, l = labels w ∧ HEq w (wordOf () l)
  | _, _, Word.nil _ => ⟨[], rfl, HEq.rfl⟩
  | _, _, Word.cons f w => by
      obtain ⟨l, hl, hw⟩ := every_word_is_of_a_list w
      refine ⟨f :: l, by rw [hl]; rfl, ?_⟩
      have := eq_of_heq hw
      subst this
      exact HEq.rfl

/-- A word that keeps no record leaves dA, and leaves dR where dR reads true. -/
theorem free_words (l : List (Option Rc)) (hl : ∀ r, some r ∉ l) : ∀ x y : St,
    Executes step (wordOf () l) x y → y.1 = x.1 ∧ (x.2 = true → y.2 = true) := by
  induction l with
  | nil =>
      intro x y h
      have e : x = y := h
      subst e
      exact ⟨rfl, id⟩
  | cons f l ih =>
      rintro x y ⟨z, ⟨-, hz⟩, hy⟩
      have h := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) z y hy
      cases f with
      | some r => exact absurd (List.mem_cons_self) (hl r)
      | none =>
          subst hz
          exact ⟨h.1, fun _ => h.2 rfl⟩

/-- The gain world meets the last sentence: once dR's record is kept dR reads true, and there the free fragment changes
nothing. -/
theorem meets_sentence_10 :
    Sentence10 (Record := fun _ => Rc) step resource calibration GainWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols keptFrag
      (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
      (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) := by
  rintro ⟨⟩ V W x₀ x y hx hk hW t ⟨⟨q, hq⟩, hrec⟩
  obtain ⟨lV, hlV, eV⟩ := every_word_is_of_a_list V
  obtain ⟨lW, hlW, eW⟩ := every_word_is_of_a_list W
  have eV := eq_of_heq eV
  have eW := eq_of_heq eW
  have hfree : ∀ r, some r ∉ lW := by
    intro r hr
    have : r ∈ kept () ⟨(), W⟩ := (mem_kept () ⟨(), W⟩ r).2 (hlW ▸ hr)
    rw [kept_is_what_the_fragments_keep W, hk] at this
    exact absurd this (Finset.notMem_empty r)
  have hW' := free_words lW hfree x y (eW ▸ hW)
  have hkeep : some (recOf (dist t)) ∈ lV := by
    have h1 : recOf (dist t) ∈ itsRecord (SentenceBySentence.keptByProtocol (Record := fun _ => Rc) protocols keptFrag ())
        (fun p s t => suff () p s (dist t)) (fun p t s => uses () p (dist t) s) t :=
      fun p hp => (keeps_iff p _).2 ((draws_iff p t).1 hp)
    have h2 : recOf (dist t) ∈ keptByFragments (Rec := fun _ => Rc) keptFrag () V := Finset.mem_coe.1 (hrec h1)
    rw [← kept_is_what_the_fragments_keep V] at h2
    exact hlV ▸ (mem_kept () ⟨(), V⟩ _).1 h2
  have value : ∀ z : St, t.1 (APFB01.physicalClass (K ()) z) = (dist t).val z := fun _ => rfl
  rw [show t.1 (APFB01.physicalClass (Cont step resource calibration GainWorld.C ()) y) = (dist t).val y from value y,
    show t.1 (APFB01.physicalClass (Cont step resource calibration GainWorld.C ()) x) = (dist t).val x from value x]
  rcases h : dist t with ⟨d, rfl | rfl⟩
  · exact hW'.1
  · rw [h] at hkeep
    have hx2 : x.2 = true := (after_its_record_dR_reads_true lV x₀).1 hkeep x (eV ▸ hx)
    show y.2 = x.2
    rw [hx2, hW'.2 hx2]

/-- **B06 holds, whole, in the gain world.** -/
theorem the_gain_world_meets_B06 :
    B06 (Record := fun _ => Rc) step resource calibration GainWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maint g) (fun p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s))
      actualJointR keptFrag (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
      (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) (fun _ _ => True) (fun _ => 1) :=
  ⟨meets_sentences_1_to_9, meets_sentence_10⟩

/-- **And the form certified on 27 November fails there:** the free fragment turns dR on where dR was not recorded. So
this form is strictly weaker than the certified one, and it lets a process that keeps no record settle an unrecorded
side one way only, with no way back. -/
theorem the_certified_form_fails_in_the_gain_world :
    ¬ AmendedB06_proposed_bill_on_processes (Record := fun _ => Rc) step resource calibration GainWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maint g) (fun p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s))
      actualJointR keptFrag (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
      (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) (fun _ _ => True) (fun _ => 1) := by
  intro h
  have h := h.2.2 () hold.2 (true, false) (true, true)
    (by rw [← kept_is_what_the_fragments_keep hold.2]; decide) ((hold_acts _ _).2 rfl)
    ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd).1 ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd).2
  have v : ∀ z : St, ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd).1 (APFB01.physicalClass (K ()) z) = z.2 := by
    intro z
    have e : dist ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd) = dRd := Equiv.apply_symm_apply _ _
    exact congrArg (fun d : Dist => d.val z) e
  exact Bool.noConfusion (((v (true, true)).symm.trans h).trans (v (true, false)))

end APFB06.SentenceBySentence.GainWorld
