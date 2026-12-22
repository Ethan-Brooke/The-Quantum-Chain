/-
name: APFBuilder_contexts_sorted_by_their_kept_marks_give_the_fields_end_and_where_a_record_can_still_be_made_objects_no_record_tells_apart_are_one
title: Contexts sorted by their kept marks give the field's end, and where a record can still be made, objects no record tells apart are one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Sort contexts by what their kept marks tell: the field's end holds on them with no premise on places; sorting after a
    knock is knocking what was sorted; every field of families is had so.
 2. Where a record can still be made after any word that keeps none, two objects that no record-keeping word tells apart
    are one. In the original one world that holds in every context at every capacity.
 3. Three ticks bring a number back to its own axis, times 2 + 2i; one or two do not.
note: Behind MSG 584. In 2, "record" is any record a continuation would keep; call 7 stays counted (Auditor 246, 247). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_ContextsSortedByTheirKeptMarksAndARecordThatCanStillBeMade

set_option autoImplicit false

namespace Builder.CallsAsReadings584

section Field

open APFOccupant.AnyRings APFSib.NoRepeats APFPaper5.K1.SideAndRing

variable {n : ℕ} {M Pt : Type*} [DecidableEq Pt]

/-- Every member of a family so sorted is one of the contexts sorted. -/
theorem a_sorted_family_is_of_contexts (tell : M → Pt) (W : Finset (M × CtxN n)) (IsCtx : CtxN n → Prop)
    (hW : ∀ c ∈ W, IsCtx c.2) : ∀ p, ∀ c ∈ heldAt tell W p, IsCtx c := by
  intro p c hc
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
  exact hW d (Finset.mem_filter.1 hd).1

/-- One family of contexts, knocked, turns its number by `i` on every ring. Nothing here is said of a point. -/
theorem one_family_of_contexts_knocked (IsCtx : CtxN n → Prop) (h8 : ∀ c, IsCtx c → ∀ k, held (c k))
    (F : SetFamily n) (hF : ∀ c ∈ F, IsCtx c) :
    numN (setDrawingKnocked F) = fun k => ⟨0, 1⟩ * numN (setDrawing F) k :=
  the_fields_end_under_call_8_and_record_107 (Pt := Unit) IsCtx h8 (fun _ => F) (fun _ => hF) ()

/-- **A1. The field's end with no premise on places:** however the kept marks are read as points. -/
theorem the_fields_end_on_sorted_contexts (tell : M → Pt) (W : Finset (M × CtxN n)) (IsCtx : CtxN n → Prop)
    (h8 : ∀ c, IsCtx c → ∀ k, held (c k)) (hW : ∀ c ∈ W, IsCtx c.2) (p : Pt) :
    numN (setDrawingKnocked (heldAt tell W p)) = fun k => ⟨0, 1⟩ * numN (setDrawing (heldAt tell W p)) k :=
  one_family_of_contexts_knocked IsCtx h8 _ (a_sorted_family_is_of_contexts tell W IsCtx hW p)

/-- **A2.** A knock turns no kept mark, so sorting after the knock is knocking what was sorted. -/
theorem sorting_after_the_knock [DecidableEq M] (tell : M → Pt) (W : Finset (M × CtxN n)) (p : Pt) :
    heldAt tell (W.image fun c => (c.1, knockCtx c.2)) p = (heldAt tell W p).image knockCtx := by
  ext c
  simp only [heldAt, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨d, ⟨⟨e, he, rfl⟩, ht⟩, rfl⟩
    exact ⟨e.2, ⟨e, ⟨he, ht⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, ⟨he, ht⟩, rfl⟩, rfl⟩
    exact ⟨(e.1, knockCtx e.2), ⟨⟨e, he, rfl⟩, ht⟩, rfl⟩

/-- **A3. Nothing is lost:** any families at finitely many points are had by sorting. -/
theorem every_field_of_families_is_sorted (FF : Pt → SetFamily n) (S : Finset Pt) :
    ∃ W : Finset (Pt × CtxN n), (∀ c ∈ W, c.2 ∈ FF c.1) ∧ ∀ p ∈ S, heldAt id W p = FF p := by
  classical
  refine ⟨S.biUnion fun p => (FF p).image fun c => (p, c), ?_, fun p hp => ?_⟩
  · intro c hc
    obtain ⟨p, _, h⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h
    exact hd
  · ext c
    simp only [heldAt, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨d, ⟨⟨q, _, e, he, rfl⟩, hq⟩, rfl⟩
      have hq' : q = p := hq
      subst hq'
      exact he
    · intro hc
      exact ⟨(p, c), ⟨⟨p, hp, c, hc, rfl⟩, rfl⟩, rfl⟩

end Field

section Records

open APFPaper1.Continuation

universe uC uF uX uK

variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}

/-- A word followed by another runs only where the first runs. -/
theorem the_first_part_runs (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop) :
    ∀ {g h k : Context} (w : Word Frag g h) (u : Word Frag h k) (x : Raw g),
      (∃ z, Executes step (w.append u) x z) → ∃ y, Executes step w x y
  | _, _, _, .nil _, _, x, _ => ⟨x, by simp [Executes]⟩
  | _, _, _, .cons f w, u, x, h => by
      simp only [Word.append, Executes] at h ⊢
      obtain ⟨z, y, hf, hz⟩ := h
      obtain ⟨y', hy'⟩ := the_first_part_runs step w u y ⟨z, hz⟩
      exact ⟨y', y, hf, hy'⟩

/-- Two words run one after the other. -/
theorem the_two_run_together (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop) :
    ∀ {g h k : Context} (w : Word Frag g h) (u : Word Frag h k) (x : Raw g) (y : Raw h) (z : Raw k),
      Executes step w x y → Executes step u y z → Executes step (w.append u) x z
  | _, _, _, .nil _, _, _, _, _, hw, hu => by
      simp only [Executes] at hw
      subst hw
      simpa only [Word.append] using hu
  | _, _, _, .cons _ w, u, _, _, _, hw, hu => by
      simp only [Word.append, Executes] at hw ⊢
      obtain ⟨m, hf, hw⟩ := hw
      exact ⟨m, hf, the_two_run_together step w u m _ _ hw hu⟩

variable {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)]

/-- **B1.** Where a record can still be made after a word that keeps none, two states that every record-keeping word
follows alike have one continuation profile. -/
theorem alike_to_every_record_keeping_word_is_one_profile
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (calibration : (g : Context) → Finset (Rec g) → NNReal) (C : Context → NNReal) (g : Context)
    (hM : ARecordCanStillBeMade step keptFrag calibration C g) (x y : Raw g)
    (h : ∀ w : WordFrom Frag g, keptByFragments keptFrag g w.2 ≠ ∅ →
      (Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g x w ↔
        Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g y w)) :
    Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g x =
      Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g y := by
  have key : ∀ a b : Raw g, (∀ w : WordFrom Frag g, keptByFragments keptFrag g w.2 ≠ ∅ →
      (Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g a w →
        Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g b w)) →
      ∀ w, Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g a w →
        Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g b w := by
    intro a b hab w hw
    by_cases h0 : keptByFragments keptFrag g w.2 = ∅
    · obtain ⟨k, u, hu, hne⟩ := hM a w hw h0
      exact ⟨the_first_part_runs step w.2 u b (hab ⟨k, w.2.append u⟩ hne hu).1, hw.2⟩
    · exact hab w h0 hw
  funext w
  exact propext ⟨key x y (fun w hw => (h w hw).1) w, key y x (fun w hw => (h w hw).2) w⟩

/-- **B2. Call 7's sentence, as the ends take it, for B01's objects:** objects no record-keeping continuation tells
apart are one. -/
theorem objects_no_record_keeping_word_tells_apart_are_one
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (calibration : (g : Context) → Finset (Rec g) → NNReal) (C : Context → NNReal) (g : Context)
    (hM : ARecordCanStillBeMade step keptFrag calibration C g) :
    ∀ o o' : APFOccupant.OnTheOriginal.Obj step (fun g w => keptByFragments keptFrag g w.2) calibration C g,
      (∀ w : {w : WordFrom Frag g // keptByFragments keptFrag g w.2 ≠ ∅},
        APFOccupant.OnTheOriginal.profileReading step (fun g w => keptByFragments keptFrag g w.2) calibration C g w.1 o =
          APFOccupant.OnTheOriginal.profileReading step (fun g w => keptByFragments keptFrag g w.2) calibration C g w.1 o') →
      o = o' := by
  intro o o'
  induction o using Quot.ind with | _ x => ?_
  induction o' using Quot.ind with | _ y => ?_
  intro h
  refine Quot.sound (alike_to_every_record_keeping_word_is_one_profile step keptFrag calibration C g hM x y ?_)
  intro w hw
  have := h ⟨w, hw⟩
  simpa [APFOccupant.OnTheOriginal.profileReading] using this

end Records

section OneWorld

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire runWire sideAt canChangeSide drawCell)

/-- It can change the side of the first place. -/
theorem it_can_change_the_first_side (b : MCtx) : (0 : Fin (b.dims.1 + 1)) ∈ canChangeSide b (runWire b.dims (writeWire b)) := by
  obtain ⟨z, hz⟩ := b.free fun _ => false
  refine ⟨z, ?_⟩
  rw [hz 0]
  simp [sideAt, runWire, writeWire, drawCell, value]

/-- A word of the one world stays in its marks' context. -/
theorem a_word_keeps_its_marks_context : ∀ {g h : Ctx}, Word Fr g h → h.2 = g.2
  | _, _, .nil _ => rfl
  | _, _, .cons f w => (a_word_keeps_its_marks_context w).trans (by
      cases f with
      | grid b f => rfl
      | marks a f => cases f <;> rfl
      | knockBoth a => rfl)

/-- **B3. In the original one world a record can still be made after any word that keeps none,** in every context and
at every capacity. -/
theorem in_the_one_world_a_record_can_still_be_made (C : NNReal) (g : Ctx) :
    ARecordCanStillBeMade (Rec := Rec) step keptFrag calibration (cap C) g := by
  classical
  rintro x ⟨⟨a', b'⟩, w⟩ ⟨⟨y, hy⟩, _⟩ h0
  obtain ⟨a, b⟩ := g
  have hb : b' = b := a_word_keeps_its_marks_context w
  subst hb
  let m : Word Fr (a', b') (a', b') := Word.single (Fr.marks a' (APFMark.Words.Fr.wire b' (writeWire b')))
  have hrun : Executes step m y (act (Fr.marks a' (APFMark.Words.Fr.wire b' (writeWire b'))) y) :=
    ⟨_, ⟨trivial, rfl⟩, rfl⟩
  have hk : keptByFragments (Rec := Rec) keptFrag (a, b') (w.append m) =
      (APFMark.Words.keptFrag b' b' b' (APFMark.Words.Fr.wire b' (writeWire b'))).map (inrE (a, b')) := by
    rw [keptByFragments_append]
    have h0' : keptByFragments (Rec := Rec) keptFrag (a, b') w = ∅ := h0
    rw [h0', Finset.empty_union]
    simp [m, Word.single, keptByFragments, keptFrag]
  have hmem : (0 : Fin (b'.dims.1 + 1)) ∈ APFMark.Words.keptFrag b' b' b' (APFMark.Words.Fr.wire b' (writeWire b')) := by
    simp only [APFMark.Words.keptFrag, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.succ_pos _, it_can_change_the_first_side b'⟩
  refine ⟨(a', b'), m, ⟨⟨_, the_two_run_together step w m x y _ hy hrun⟩, ?_⟩, ?_⟩
  · show calibration (a, b') (keptByFragments (Rec := Rec) keptFrag (a, b') (w.append m)) ≤ cap C (a, b')
    rw [hk]
    simp only [calibration, cap, Finset.card_map]
    refine le_trans ?_ (le_add_of_nonneg_left C.2)
    have hle : (APFMark.Words.keptFrag b' b' b' (APFMark.Words.Fr.wire b' (writeWire b'))).card ≤ b'.dims.1 + 1 := by
      simpa using Finset.card_le_univ (APFMark.Words.keptFrag b' b' b' (APFMark.Words.Fr.wire b' (writeWire b')))
    have := (Nat.cast_le (α := NNReal)).2 hle
    simpa [APFMark.Words.cap, APFMark.Inside.cap, APFMark.Listed.cap] using this
  · show keptByFragments (Rec := Rec) keptFrag (a, b') (w.append m) ≠ ∅
    rw [hk]
    exact Finset.Nonempty.ne_empty ⟨_, Finset.mem_map_of_mem _ hmem⟩

/-- **B4. Call 7's sentence is a theorem of the original one world,** with "record" read as any record a continuation
would keep. -/
theorem in_the_one_world_objects_no_record_tells_apart_are_one (C : NNReal) (g : Ctx) :
    ∀ o o' : APFOccupant.OnTheOriginal.Obj step resource calibration (cap C) g,
      (∀ w : {w : WordFrom Fr g // resource g w ≠ ∅},
        APFOccupant.OnTheOriginal.profileReading step resource calibration (cap C) g w.1 o =
          APFOccupant.OnTheOriginal.profileReading step resource calibration (cap C) g w.1 o') → o = o' :=
  objects_no_record_keeping_word_tells_apart_are_one (Rec := Rec) step keptFrag calibration (cap C) g
    (in_the_one_world_a_record_can_still_be_made C g)

end OneWorld

section Relay

open APFTwoG APFTwoG.MarkWorld

/-- **C1.** Three ticks bring every number back to its own axis, times 2 + 2i. -/
theorem three_ticks_bring_a_number_back (q : NumG) :
    relay (relay (relay q)) = ⟨2 * q.r - 2 * q.x, 2 * q.x + 2 * q.r, 2 * q.y - 2 * q.z, 2 * q.z + 2 * q.y⟩ := by
  ext <;> simp [relay] <;> ring

/-- **C2.** One tick does not, and two do not: the number wholly on one heading is left on both. -/
theorem one_or_two_ticks_do_not :
    (relay ⟨1, 0, 0, 0⟩).y ≠ 0 ∧ (relay (relay ⟨1, 0, 0, 0⟩)).y ≠ 0 := by
  constructor <;> simp [relay]

end Relay

end Builder.CallsAsReadings584
