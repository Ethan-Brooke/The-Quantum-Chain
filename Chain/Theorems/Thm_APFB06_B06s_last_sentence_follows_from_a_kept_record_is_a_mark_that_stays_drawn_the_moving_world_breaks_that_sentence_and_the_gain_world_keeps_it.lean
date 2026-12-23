/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_B06s_last_sentence_follows_from_a_kept_record_is_a_mark_that_stays_drawn_the_moving_world_breaks_that_sentence_and_the_gain_world_keeps_it
title: B06's last sentence follows from "a kept record is a mark that stays drawn"
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 20:49 Pacific: "That last sentence of b06 can be derived". FOUNDATION_INPUTS revision
 2026-12-21.1: the basement's "A kept record is a mark that stays drawn." (the author's yes of 2026-11-25 19:44), and
 B06's sentences 5, 8 and 10. The form of B06 in Def_APFB06_B06AtRevision20261221_1..., which is PROPOSED.
status: PROVED (standard axioms), of the typed forms, which are PROPOSED. 5 to 7 are said of supplied worlds.
statement: in words.
 1. If a kept record's mark stays drawn until it is written over, then a process that keeps no record changes nothing
    that is recorded: B06's last sentence. 2. So B06 whole follows from its other nine sentences and that one.
 3. Read outright, the kept-record sentence says more: since a process keeps what its parts keep, no later process turns a
    recorded distinction, whatever it keeps. So the outright reading gives the last sentence too.
 4. By sentences 5 and 8, a process that keeps no record holds the record of no tested distinction: it draws nothing.
 5. The moving world of row 3764, which meets every sentence of B06 but the last, breaks the kept-record sentence.
 6. The last sentence does not give the kept-record sentence back: with another book for the same steps the last sentence
    holds, and a step that keeps one record turns a distinction whose record it does not write on.
 7. The kept-record sentence, even outright, stands together with all of B06 in the gain world, where a process that keeps
    no record does turn an unrecorded side.
note: Row 3764 stands: the last sentence does not follow from the rest of B06 alone. What is used here is the basement's
 sentence, read as Def 1 reads it. Under a reading in which a process that keeps no record may end a record, nothing here
 derives the last sentence. 6 is said of the last sentence, not of B06 whole.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_AKeptRecordIsAMarkThatStaysDrawnTypedOnB06sOwnWordsUntilItIsWrittenOverAndOutright
import Theorems.Thm_APFB06_the_moving_world_meets_every_sentence_of_B06_but_the_last_so_the_last_does_not_follow_from_the_others
import Theorems.Thm_APFB06_the_gain_world_meets_B06_whole_where_the_form_certified_on_27_November_fails_so_a_free_process_may_settle_an_unrecorded_side_one_way_only

set_option autoImplicit false

namespace APFB06.SentenceBySentence
open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1

section Form
variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
variable [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)

/-- **1. B06's last sentence.** A process that keeps no record writes on none, so what is recorded stays. -/
theorem the_last_sentence_from_a_mark_that_stays_drawn
    (h : StaysUntilWrittenOver step resource calibration C D protocols keptFrag sufficient usesToRealize) :
    Sentence10 step resource calibration C D protocols keptFrag sufficient usesToRealize := by
  intro g V W x₀ x y hx hk hW t ht
  exact h g V W x₀ x y hx hW t ht fun a _ ha => by
    rw [hk] at ha
    exact Finset.notMem_empty a ha

/-- **2. B06 whole**, from its other nine sentences and the basement's. -/
theorem B06_whole_from_its_other_sentences_and_a_mark_that_stays_drawn
    (h9 : Sentences1To9 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested
      epsilon)
    (h : StaysUntilWrittenOver step resource calibration C D protocols keptFrag sufficient usesToRealize) :
    B06 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon :=
  ⟨h9, the_last_sentence_from_a_mark_that_stays_drawn step resource calibration C D protocols keptFrag sufficient
    usesToRealize h⟩

/-- A process keeps what its parts keep, and nothing else. -/
theorem kept_append (g : Context) : ∀ {a b c : Context} (V : Word Frag a b) (W : Word Frag b c),
    keptByFragments keptFrag g (V.append W) = keptByFragments keptFrag g V ∪ keptByFragments keptFrag g W
  | _, _, _, Word.nil _, W => (Finset.empty_union _).symm
  | _, _, _, Word.cons f V, W => by
      show keptFrag g _ _ f ∪ keptByFragments keptFrag g (V.append W) = _
      rw [kept_append g V W, ← Finset.union_assoc]
      rfl

/-- **3. Read outright, the sentence says more:** since a process keeps what its parts keep, no later process of the
context turns a recorded distinction, whatever it keeps. -/
theorem read_outright_nothing_turns_what_is_recorded
    (h : DrawnWhereItEnds step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (g : Context) (V W : Word Frag g g) (x₀ x y : Raw g) (hx : Executes step V x₀ x) (hW : Executes step W x y)
    (t : Task (Cont step resource calibration C g) (D g))
    (ht : RecordKept (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)
      (↑(keptByFragments keptFrag g V)) t) :
    t.1 (APFB01.physicalClass (Cont step resource calibration C g) y) =
      t.1 (APFB01.physicalClass (Cont step resource calibration C g) x) := by
  rw [h g V x₀ x hx t ht]
  refine h g (V.append W) x₀ y ((executes_append step V W x₀ y).2 ⟨x, hx, hW⟩) t (recordKept_mono ?_ ht)
  rw [kept_append]
  exact Finset.coe_subset.2 Finset.subset_union_left

/-- So the outright reading gives the other one. -/
theorem read_outright_it_stays_until_written_over
    (h : DrawnWhereItEnds step resource calibration C D protocols keptFrag sufficient usesToRealize) :
    StaysUntilWrittenOver step resource calibration C D protocols keptFrag sufficient usesToRealize :=
  fun g V W x₀ x y hx hW t ht _ =>
    read_outright_nothing_turns_what_is_recorded step resource calibration C D protocols keptFrag sufficient
      usesToRealize h g V W x₀ x y hx hW t ht

/-- **4. A process that keeps no record draws nothing:** by sentences 5 and 8, it holds the record of no tested
distinction. -/
theorem a_process_that_keeps_no_record_draws_nothing_tested
    (h5 : Sentence5 step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (h8 : Sentence8 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (g : Context) (W : Word Frag g g) (hk : keptByFragments keptFrag g W = ∅)
    (t : Task (Cont step resource calibration C g) (D g)) (ht : tested g t) :
    ¬ RecordKept (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)
      (↑(keptByFragments keptFrag g W)) t := by
  intro hr
  obtain ⟨q₀, -, h0⟩ := h8 g
  refine Finset.notMem_empty t (h0 t ht ((to_draw_is_to_keep_its_record (h5 g) q₀ t).2 ?_))
  refine recordKept_mono ?_ hr
  rw [hk, Finset.coe_empty]
  exact Set.empty_subset _

end Form

namespace MovingWorld
open APFB06.MovingWorld

local notation "keptFrag" => (fun (_ _ _ : Unit) (f : Option Rc) => Option.elim f (∅ : Finset Rc) (fun r => (singleton r : Finset Rc)))
local notation "Tk" => Task (K ()) (physicalDomain (K ()) (Delta ()) (hresp ()))
local notation "dist" => (taskEquiv (K ()) (Delta ()) (hresp ()))
/-- Another book for the same steps: the turning fragment keeps dA's record. -/
local notation "otherBook" => (fun (_ _ _ : Unit) (f : Option Rc) => (singleton (Option.getD f Rc.ra) : Finset Rc))

/-- **5. The world of row 3764 breaks the basement's sentence:** there a kept record's mark does not stay drawn. -/
theorem a_kept_mark_does_not_stay_drawn_in_the_moving_world :
    ¬ StaysUntilWrittenOver (Record := fun _ => Rc) step resource calibration MovingWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols keptFrag
      (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
      (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) := fun h =>
  the_last_sentence_fails_in_the_moving_world
    (the_last_sentence_from_a_mark_that_stays_drawn _ _ _ _ _ _ _ _ _ h)

theorem every_fragment_of_the_other_book_keeps_a_record : ∀ {a b : Unit} (W : Word Frag a b),
    keptByFragments (Rec := fun _ => Rc) otherBook () W = ∅ → ∀ x y : St, Executes step W x y → x = y
  | _, _, Word.nil _, _, _, _, h => h
  | _, _, Word.cons f W, hk, _, _, _ => by
      have h : Option.getD f Rc.ra ∈ (singleton (Option.getD f Rc.ra) : Finset Rc) ∪
        keptByFragments (Rec := fun _ => Rc) otherBook () W :=
          Finset.mem_union_left _ (Finset.mem_singleton_self _)
      have hk' : (singleton (Option.getD f Rc.ra) : Finset Rc) ∪
        keptByFragments (Rec := fun _ => Rc) otherBook () W = ∅ := hk
      rw [hk'] at h
      exact absurd h (Finset.notMem_empty _)

/-- **6. The last sentence does not give the basement's back.** With the other book the turning step keeps dA's record
and turns dR, whose record it does not write on. The last sentence holds, since only doing nothing keeps no record. -/
theorem the_last_sentence_does_not_give_the_basements :
    Sentence10 (Record := fun _ => Rc) step resource calibration MovingWorld.C
        (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols otherBook
        (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
        (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) ∧
      ¬ StaysUntilWrittenOver (Record := fun _ => Rc) step resource calibration MovingWorld.C
        (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols otherBook
        (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
        (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) := by
  constructor
  · rintro ⟨⟩ V W x₀ x y - hk hW t -
    rw [every_fragment_of_the_other_book_keeps_a_record W hk x y hW]
  · intro h
    have e : dist ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd) = dRd := Equiv.apply_symm_apply _ _
    have er : recOf (dist ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd)) = Rc.rr := by rw [e]; rfl
    -- the protocol that keeps dR's record alone
    have hone : Draws (SentenceBySentence.keptByProtocol (Record := fun _ => Rc) protocols otherBook ())
        (fun p s t => suff () p s (dist t)) (fun p t s => uses () p (dist t) s) (pOf [Rc.rr])
        ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd) := by
      refine ⟨_, fun _ ha => ha, ?_, trivial⟩
      show recOf (dist _) ∈ _
      rw [er]
      show Rc.rr ∈ (↑(keptByFragments (Rec := fun _ => Rc) otherBook () (wordOf () [some Rc.rr])) : Set Rc)
      rw [Finset.mem_coe]
      decide
    have hrec : ∀ a ∈ itsRecord (SentenceBySentence.keptByProtocol (Record := fun _ => Rc) protocols otherBook ())
        (fun p s t => suff () p s (dist t)) (fun p t s => uses () p (dist t) s)
        ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd), a = Rc.rr := by
      intro a ha
      have h1 : a ∈ (↑(keptByFragments (Rec := fun _ => Rc) otherBook () (wordOf () [some Rc.rr])) : Set Rc) :=
        ha _ hone
      rw [Finset.mem_coe] at h1
      revert h1
      cases a <;> decide
    have h := h () (wordOf () [some Rc.rr]) hold.2 (true, true) (true, true) (true, false)
      ⟨(true, true), ⟨rfl, rfl⟩, rfl⟩ ((hold_acts _ _).2 rfl)
      ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd) ⟨⟨_, hone⟩, fun a ha => ha _ hone⟩
      (fun a ha => by rw [hrec a ha]; decide)
    have v : ∀ z : St, ((taskEquiv (K ()) (Delta ()) (hresp ())).symm dRd).1 (APFB01.physicalClass (K ()) z) = z.2 :=
      fun z => congrArg (fun d : Dist => d.val z) e
    exact Bool.noConfusion (((v (true, false)).symm.trans h).trans (v (true, true)))

end MovingWorld

namespace GainWorld
open APFB06.GainWorld

local notation "keptFrag" => (fun (_ _ _ : Unit) (f : Option Rc) => Option.elim f (∅ : Finset Rc) (fun r => (singleton r : Finset Rc)))
local notation "dist" => (taskEquiv (K ()) (Delta ()) (hresp ()))

/-- A word that keeps ra leaves dA reading true, and every later fragment keeps it so. -/
theorem after_its_record_dA_reads_true : ∀ (l : List (Option Rc)) (x : St),
    (some Rc.ra ∈ l → (∀ y, Executes step (wordOf () l) x y → y.1 = true)) ∧
      (x.1 = true → ∀ y, Executes step (wordOf () l) x y → y.1 = true)
  | [], x => ⟨fun h => absurd h (by simp), fun h y hy => by
      have e : x = y := hy
      rw [← e]; exact h⟩
  | f :: l, x => by
      have ih := fun z => after_its_record_dA_reads_true l z
      have next : x.1 = true → ∀ y, Executes step (wordOf () (f :: l)) x y → y.1 = true := by
        rintro h y ⟨z, ⟨-, hz⟩, hy⟩
        refine (ih z).2 ?_ y hy
        subst hz
        cases f with
        | none => exact h
        | some a => exact h
      refine ⟨fun h y hyw => ?_, next⟩
      obtain ⟨z, ⟨hr, hz⟩, hy⟩ := hyw
      rcases List.mem_cons.1 h with e | h
      · subst e
        exact next hr y ⟨z, ⟨hr, hz⟩, hy⟩
      · exact (ih z).1 h y hy

/-- **7. The basement's sentence, even read outright, stands together with all of B06,** in a world where a process that
keeps no record does turn an unrecorded side. -/
theorem a_kept_mark_stays_drawn_in_the_gain_world :
    DrawnWhereItEnds (Record := fun _ => Rc) step resource calibration GainWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols keptFrag
      (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
      (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) := by
  rintro ⟨⟩ V x₀ x hx t ⟨-, hrec⟩
  obtain ⟨lV, hlV, eV⟩ := every_word_is_of_a_list V
  have eV := eq_of_heq eV
  have hkeep : some (recOf (dist t)) ∈ lV := by
    have h1 : recOf (dist t) ∈ itsRecord (SentenceBySentence.keptByProtocol (Record := fun _ => Rc) protocols keptFrag ())
        (fun p s t => suff () p s (dist t)) (fun p t s => uses () p (dist t) s) t :=
      fun p hp => (keeps_iff p _).2 ((draws_iff p t).1 hp)
    have h2 : recOf (dist t) ∈ keptByFragments (Rec := fun _ => Rc) keptFrag () V := Finset.mem_coe.1 (hrec h1)
    rw [← kept_is_what_the_fragments_keep V] at h2
    exact hlV ▸ (mem_kept () ⟨(), V⟩ _).1 h2
  show (dist t).val x = true
  rcases h : dist t with ⟨d, rfl | rfl⟩
  · rw [h] at hkeep
    exact (after_its_record_dA_reads_true lV x₀).1 hkeep x (eV ▸ hx)
  · rw [h] at hkeep
    exact (after_its_record_dR_reads_true lV x₀).1 hkeep x (eV ▸ hx)

/-- B06 whole in the gain world, by the new route. -/
theorem the_gain_world_meets_B06_by_the_new_route :
    B06 (Record := fun _ => Rc) step resource calibration GainWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maint g) (fun p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s))
      actualJointR keptFrag (fun g p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
      (fun g p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s) (fun _ _ => True) (fun _ => 1) :=
  B06_whole_from_its_other_sentences_and_a_mark_that_stays_drawn _ _ _ _ _ _ _ _ _ _ _ _ _ meets_sentences_1_to_9
    (read_outright_it_stays_until_written_over _ _ _ _ _ _ _ _ _ a_kept_mark_stays_drawn_in_the_gain_world)

end GainWorld
end APFB06.SentenceBySentence
