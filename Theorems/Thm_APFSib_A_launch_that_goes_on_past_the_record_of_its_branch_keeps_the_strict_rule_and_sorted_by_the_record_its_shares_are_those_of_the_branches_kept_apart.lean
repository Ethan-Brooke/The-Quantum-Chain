/-
name: APFSib_A_launch_that_goes_on_past_the_record_of_its_branch_keeps_the_strict_rule_and_sorted_by_the_record_its_shares_are_those_of_the_branches_kept_apart
title: A launch that goes on past the record of its branch keeps the strict rule and sorted by the record its shares are those of the branches kept apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 One launch, from a page with no record: a run of the branch with its turn of the tag, then the outputs of the spare ring, then the test chosen by what they say, then what stands marked along one ring of the tag that stands the same in every branch.
 Proved here: open_beside, one_leaves, one_does, still_sideways, found_reads, after_the_branch, after_the_test, one_beside_each, read_beside, along_the_ring, goes_app, goes_drawing, leaves_what_was_drawn, every_launch_goes, the_bill_of_a_launch, sorted_is, read_and_sort, read_it_or_never_look, a_quiet_ring.
note: Sib 703 and its follow-up, passed by Auditor 340, 341 and 350. The limits are hers. The list of branches, the tag and its turns are supplied. What is equal is the shares, and not the histories or their cost, and no one device is claimed for every menu. The plain merge is right on the prepared pair and can return twice the whole elsewhere, so a question on every state takes the tag at right angles and the sweep, with a reference m times as large, and a complete measurement takes the outcome left over. The record says which branch for a fixed menu, read at the slot set beforehand. The tag is kept only where the pair has no steps but the two members' own: the full drawing has a way round it. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ALaunchThatDrawsWhichBranchItIsAndThenIsTestedAsTheRecordSaysAndTheSharesSortedByTheRecord
import Theorems.Thm_APFSib_The_outputs_of_a_spare_ring_say_which_branch_ran_at_one_unit_a_ring_of_the_tag_and_under_the_strict_rule_no_run_of_the_two_members_own_that_may_still_be_done_turns_the_tag
import Definitions.Def_APFSib_TagsTurnedByHalfTurnsAndARingKeptSpareThatStandsSideways

set_option autoImplicit false

namespace APFSib.ItsOwnStates.BranchTag

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder

variable {m n k c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)}

theorem open_beside {r q : Fin n} : Open (spareRing r) q ↔ q ≠ r := by
  constructor
  · rintro h rfl; exact h false (by simp [spareRing])
  · intro h b hb
    simp only [spareRing, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb
    rcases hb with hb | hb <;> exact h hb.1

variable {r : Fin n} {e : Fin k ≃ {q : Fin n // Open (spareRing r) q}} {x₀ : F.X}

theorem one_leaves (l : List (setAside F r e x₀).Step) : Leaves (one l) (spareRing r) := (as_one l).choose_spec.1

theorem one_does (l : List (setAside F r e x₀).Step) (x : (setAside F r e x₀).X) : ((setAside F r e x₀).run l x).1 = F.run (one l).steps x.1 := (as_one l).choose_spec.2 x

theorem still_sideways (h : Sideways (F.reads x₀) r) (x : (setAside F r e x₀).X) : Sideways (F.reads x.1) r := by
  rw [Sideways, x.2 (r, false) (by simp [spareRing]), x.2 (r, true) (by simp [spareRing])]; exact h

variable (b : Both A F C)

theorem found_reads (t : Tags A c) (x : (setAside F r e x₀).X) : C.reads (found C t x) = across t.start.reads (F.reads x.1) := (C.every _).choose_spec

theorem after_the_branch (t : Tags A c) (j : Fin c) (l : List (setAside F r e x₀).Step) (x : (setAside F r e x₀).X) :
    C.reads (C.run (Own.andThen (atTag b (t.turn j)) (atIt b (one l))).steps (found C t x)) = across (t.at j).reads (F.reads ((setAside F r e x₀).run l x).1) := by
  show C.reads (C.run ((atTag b (t.turn j)).steps ++ (atIt b (one l)).steps) _) = _
  rw [run_app, one_does]
  exact atIt_is b (one l) _ x.1 _ (atTag_is b (t.turn j) t.start.1 _ _ (found_reads t x))

theorem after_the_test (t : Tags A c) (j : Fin c) (l l' : List (setAside F r e x₀).Step) (x : (setAside F r e x₀).X) {z : C.X}
    (hz : C.reads z = across (t.at j).reads (F.reads ((setAside F r e x₀).run l x).1)) :
    C.reads (C.run (atIt b (one l')).steps z) = across (t.at j).reads (F.reads ((setAside F r e x₀).run l' ((setAside F r e x₀).run l x)).1) := by
  rw [one_does l']; exact atIt_is b (one l') _ _ z hz

theorem one_beside_each {a : Outs m} {x : Outs n} (ha : Halves a) (hr : Sideways x r) : ((ofRing m r).filter fun p => across a x p = true).card = m := by
  have this := one_of_two ha hr
  have e : ((ofRing m r).filter fun p => across a x p = true).card = (Finset.univ : Finset (Fin m)).card := by
    refine (Finset.card_bij (fun i _ => (ringAt (i, r), !across a x (ringAt (i, r), false))) ?_ ?_ ?_).symm
    · intro i _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      have := this i
      show across a x (ringAt (i, r), !across a x (ringAt (i, r), false)) = true
      cases h : across a x (ringAt (i, r), false)
      · cases h' : across a x (ringAt (i, r), true)
        · exact absurd (h.trans h'.symm) this
        · exact h'
      · exact h
    · intro i _ i' _ h
      have := ringAt.injective (Prod.mk.inj h).1
      exact (Prod.mk.inj this).1
    · intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      obtain ⟨p, d⟩ := p
      obtain ⟨⟨i, r'⟩, rfl⟩ := ringAt.surjective p
      have hr' : r' = r := by
        have := (Finset.mem_filter.1 p1).2
        rwa [Equiv.symm_apply_apply] at this
      subst hr'
      refine ⟨i, Finset.mem_univ _, Prod.ext rfl ?_⟩
      have := this i
      show (!across a x (ringAt (i, r'), false)) = d
      cases d
      · simpa using p2
      · cases h : across a x (ringAt (i, r'), false)
        · rfl
        · exact absurd (h.trans p2.symm) this
  rw [e, Finset.card_univ, Fintype.card_fin]

/-- beside a ring of the tag that has both its outputs marked, the member reads turned over; beside one that has neither, it reads as it stands -/
theorem read_beside {a : Outs m} {y : Outs n} {i : Fin m} {d : Bool} (hd : ∀ β, a (i, β) = d) (q : Fin n) (β : Bool) : across a y (ringAt (i, q), β) = xor d (y (q, β)) := by
  have h := a_pair_reads_the_product a y i q
  simp only [phases, hd] at h
  have g : ph (across a y (ringAt (i, q), false)) (across a y (ringAt (i, q), true)) = ph (xor d (y (q, false))) (xor d (y (q, true))) := by
    rw [h]; cases d <;> cases y (q, false) <;> cases y (q, true) <;> simp [ph]
  obtain ⟨p, p'⟩ := ph_inj g
  cases β
  · exact p
  · exact p'

/-- what stands marked along the ring is what stands marked on the member, or the rest -/
theorem along_the_ring {a : Outs m} {i : Fin m} {d : Bool} (hd : ∀ β, a (i, β) = d) (w : (setAside F r e x₀).X) :
    (((along n i r).filter fun p => across a (F.reads w.1) p = true).card : ℝ) - k = way d * ((marked w).card - k) := by
  classical
  have c1 : ((along n i r).filter fun p => across a (F.reads w.1) p = true).card = (Finset.univ.filter fun q : Rd k => xor d ((setAside F r e x₀).reads w q) = true).card := by
    refine (Finset.card_bij (fun (q : Rd k) _ => (ringAt (i, (e q.1).1), q.2)) ?_ ?_ ?_).symm
    · intro q hq
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Equiv.symm_apply_apply]; exact ⟨rfl, open_beside.1 (e q.1).2⟩
      · rw [read_beside hd]; exact (Finset.mem_filter.1 hq).2
    · intro p _ q _ h
      obtain ⟨u, v⟩ := Prod.mk.inj h
      exact Prod.ext (e.injective (Subtype.ext (Prod.mk.inj (ringAt.injective u)).2)) v
    · intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      obtain ⟨p, β⟩ := p
      obtain ⟨⟨i', q⟩, rfl⟩ := ringAt.surjective p
      have h := (Finset.mem_filter.1 p1).2
      rw [Equiv.symm_apply_apply] at h
      obtain ⟨h1, h2⟩ := h
      have h1' : i' = i := h1
      subst h1'
      refine ⟨(e.symm ⟨q, open_beside.2 h2⟩, β), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [read_beside hd] at p2
      show xor d (F.reads w.1 ((e (e.symm ⟨q, open_beside.2 h2⟩)).1, β)) = true
      simpa using p2
  rw [c1]
  cases d
  · simp [way, marked]
  · have s := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Rd k))) fun q => (setAside F r e x₀).reads w q = true
    have t : (Finset.univ : Finset (Rd k)).card = 2 * k := by simp [Rd, mul_comm]
    have f : (Finset.univ.filter fun q : Rd k => xor true ((setAside F r e x₀).reads w q) = true) = Finset.univ.filter fun q => ¬ (setAside F r e x₀).reads w q = true :=
      Finset.filter_congr fun q _ => by simp
    rw [f]
    rw [t] at s
    have s' : ((marked w).card : ℝ) + ((Finset.univ.filter fun q => ¬ (setAside F r e x₀).reads w q = true).card : ℝ) = 2 * k := by exact_mod_cast s
    simp only [way, if_true]; linarith

theorem goes_app (h h' : List (Act C)) (s : Stand C) : Goes (h ++ h') s ↔ Goes h s ∧ Goes h' (reach h s) := by
  induction h generalizing s with
  | nil => exact ⟨fun g => ⟨trivial, g⟩, fun g => g.2⟩
  | cons a h ih =>
    constructor
    · intro g; have := (ih (go a s)).1 g.2; exact ⟨⟨g.1, this.1⟩, this.2⟩
    · intro g; exact ⟨g.1.1, (ih (go a s)).2 ⟨g.1.2, g.2⟩⟩

theorem goes_drawing (O : Finset (Rd (m * n))) (s : Stand C) : Goes (drawing O) s := by
  have : ∀ (l : List (Rd (m * n))) (s : Stand C), Goes (l.map Act.draw) s := fun l => by
    induction l with
    | nil => exact fun _ => trivial
    | cons o l ih => exact fun s => ⟨trivial, ih _⟩
  exact this _ s

/-- a run of the member's own that leaves the spare ring alone leaves alone whatever was drawn of it, beside every ring of the tag -/
theorem leaves_what_was_drawn (v : Own F) (hv : Leaves v (spareRing r)) {K : Finset (Rd (m * n))} (hK : K ⊆ ofRing m r) : Leaves (atIt b v) K := by
  refine leaves_by_its_matrix fun s hs t => ?_
  obtain ⟨β, hβ⟩ := not_forall.1 hs
  have hs' := (Finset.mem_filter.1 (hK (not_not.1 hβ))).2
  obtain ⟨⟨i, q⟩, rfl⟩ := ringAt.surjective s
  rw [Equiv.symm_apply_apply] at hs'
  have hq : q = r := hs'
  subst hq
  obtain ⟨⟨i', q'⟩, rfl⟩ := ringAt.surjective t
  have M : ract (atIt b v).word = inFirst n 1 * inSecond m (ract v.word) := by rw [(second_iff v (atIt b v)).1 (atIt_is b v), map_one, one_mul]
  rw [M, entry, row_of_a_recorded hv (fun o => open_beside.1 o rfl) q', Matrix.one_apply]
  by_cases h1 : i = i'
  · subst h1
    by_cases h2 : q' = q
    · subst h2; simp
    · rw [if_neg h2, mul_zero, if_neg fun h => h2 (Prod.mk.inj (ringAt.injective h)).2]
  · rw [if_neg h1, zero_mul, if_neg fun h => h1 (Prod.mk.inj (ringAt.injective h)).1.symm]

/-- **1. Every launch keeps the strict rule** -/
theorem every_launch_goes (t : Tags A c) (i : Fin m) (j : Fin c) (l l' : List (setAside F r e x₀).Step) (x : (setAside F r e x₀).X) : Goes (launch b t i j l l') (found C t x, ∅) := by
  refine (goes_app _ _ _).2 ⟨⟨fun _ i hi => absurd hi (Finset.notMem_empty i), trivial⟩, (goes_app _ _ _).2 ⟨goes_drawing _ _, (goes_app _ _ _).2 ⟨⟨?_, trivial⟩, goes_drawing _ _⟩⟩⟩
  refine leaves_what_was_drawn b _ (one_leaves l') ?_
  rw [reach_drawing]
  show (∅ ∪ _ : Finset (Rd (m * n))) ⊆ _
  rw [Finset.empty_union]; exact Finset.filter_subset _ _

/-- **1. Its bill:** a unit for each ring of the tag, for the record that says which; and then what the member is billed for the test, counted from the bottom up or from the top down -/
theorem the_bill_of_a_launch (eps : ℝ) (hx : Sideways (F.reads x₀) r) (t : Tags A c) (ht : ∀ j, Halves (t.at j).reads) {i : Fin m} {d : Bool} (hd : ∀ j β, (t.at j).reads (i, β) = d) (j : Fin c)
    (l l' : List (setAside F r e x₀).Step) (x : (setAside F r e x₀).X) :
    billed eps (launch b t i j l l') (found C t x) - eps * m - eps * k = way d * (eps * ((marked ((setAside F r e x₀).run l' ((setAside F r e x₀).run l x))).card - k)) := by
  set z₁ := C.run (Own.andThen (atTag b (t.turn j)) (atIt b (one l))).steps (found C t x) with h1
  have r1 : C.reads z₁ = across (t.at j).reads (F.reads ((setAside F r e x₀).run l x).1) := after_the_branch b t j l x
  set z₂ := C.run (atIt b (one l')).steps z₁ with h2
  have r2 : C.reads z₂ = across (t.at j).reads (F.reads ((setAside F r e x₀).run l' ((setAside F r e x₀).run l x)).1) := after_the_test b t j l l' x r1
  have R : reach (launch b t i j l l') (found C t x, ∅) = (z₂, (ofRing m r).filter (fun p => C.reads z₁ p = true) ∪ (along n i r).filter fun p => C.reads z₂ p = true) := by
    rw [launch, reach_app, show reach [Act.run (Own.andThen (atTag b (t.turn j)) (atIt b (one l)))] (found C t x, (∅ : Finset (Rd (m * n)))) = (z₁, ∅) from rfl, reach_app, reach_drawing, reach_app,
      show ∀ B, reach [Act.run (atIt b (one l'))] (z₁, B) = (z₂, B) from fun _ => rfl, reach_drawing, Finset.empty_union]
  have dis : Disjoint ((ofRing m r).filter fun p => C.reads z₁ p = true) ((along n i r).filter fun p => C.reads z₂ p = true) :=
    Finset.disjoint_left.2 fun p hp hq => (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2.2 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
  have c1 : ((ofRing m r).filter fun p => C.reads z₁ p = true).card = m := by rw [r1]; exact one_beside_each (ht j) (still_sideways hx _)
  have c2 : (((along n i r).filter fun p => C.reads z₂ p = true).card : ℝ) - k = way d * ((marked ((setAside F r e x₀).run l' ((setAside F r e x₀).run l x))).card - k) := by rw [r2]; exact along_the_ring (hd j) _
  rw [billed, R, Finset.card_union_of_disjoint dis, c1]
  push_cast
  have : eps * ((m : ℝ) + (((along n i r).filter fun p => C.reads z₂ p = true).card : ℝ)) - eps * m - eps * k = eps * ((((along n i r).filter fun p => C.reads z₂ p = true).card : ℝ) - k) := by ring
  rw [this, c2]; ring

theorem sorted_is (eps : ℝ) (hx : Sideways (F.reads x₀) r) (t : Tags A c) (ht : ∀ j, Halves (t.at j).reads) {i : Fin m} {d : Bool} (hd : ∀ j β, (t.at j).reads (i, β) = d)
    (T : Tests' (setAside F r e x₀)) (j : Fin c) (S : List (Own (setAside F r e x₀))) (P : List (Seen (setAside F r e x₀))) : sortedOwn b eps t i T j S P = way d * own eps T S P := by
  have sm : ∀ (q : ℝ) (l : List ℝ), q * l.sum = (l.map fun z => q * z).sum := fun q l => by
    induction l with
    | nil => simp
    | cons z l ih => rw [List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons]
  rw [sortedOwn, own, score, sm, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun a _ => ?_
  rw [List.map_flatMap]
  refine List.flatMap_congr fun u _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rw [the_bill_of_a_launch b eps hx t ht hd]
  simp only [Function.comp_apply, net]
  rw [show standing (Seen.go (T.test a.reads) (Seen.go u x)) = marked ((setAside F r e x₀).run (T.test a.reads).steps ((setAside F r e x₀).run u.steps x.1)) from rfl]
  ring

/-- **2. Read the record and sort by it: every share is what the branches kept apart return.** It is read from whole bills, each launch paying for its own record -/
theorem read_and_sort (eps : ℝ) (hx : Sideways (F.reads x₀) r) (t : Tags A c) (ht : ∀ j, Halves (t.at j).reads) {i : Fin m} {d : Bool} (hd : ∀ j β, (t.at j).reads (i, β) = d)
    (T : Tests' (setAside F r e x₀)) (N L : ℕ) (j₀ : Fin c) (S : Fin c → List (Own (setAside F r e x₀))) (G : List (List (Seen (setAside F r e x₀)))) :
    sortedShare b eps t i T N L j₀ S G = shareOf eps T N L (List.ofFn S) G := by
  have w0 : way d ≠ 0 := by cases d <;> simp [way]
  rw [sortedShare, shareOf, List.map_ofFn, List.sum_ofFn]
  simp only [sorted_is b eps hx t ht hd T, List.sum_map_mul_left, ← Finset.mul_sum, Function.comp_apply]
  rw [mul_left_comm, mul_div_mul_left _ _ w0]

/-- **3. To read the record and sort by it, or never to look, returns the same.** On the one side the whole histories above. On the other nothing is recorded, all the branches are brought together with their
tags, and tag and member are tested whole -/
theorem read_it_or_never_look (hm : 0 < m) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1) {C' : Context (m * k)} (b' : Both A (setAside F r e x₀) C') (eps eps' : ℝ) (he : eps ≠ 0) (he' : eps' ≠ 0)
    (hx : Sideways (F.reads x₀) r) (t : Tags A c) (ht : ∀ j, Halves (t.at j).reads) {i : Fin m} {d : Bool} (hd : ∀ j β, (t.at j).reads (i, β) = d)
    (T : Tests' (setAside F r e x₀)) (T' : Tests' C') (N L : ℕ) (j₀ : Fin c) (S : Fin c → List (Own (setAside F r e x₀))) (G : List (List (Seen (setAside F r e x₀)))) :
    sortedShare b eps t i T N L j₀ S G = shareOf eps' T' N L [together b' t S] (G.map (List.map (beside b' hA t.start))) := by
  have any : ∀ (ε : ℝ), ε ≠ 0 → shareOf ε T N L (List.ofFn S) G = shareOf 1 T N L (List.ofFn S) G := fun ε h => by
    have o : ∀ S P, own ε T S P = ε * own 1 T S P := fun S P => by rw [own_is_size, own_is_size, one_mul]
    simp only [shareOf, o, List.sum_map_mul_left]
    rw [mul_left_comm, mul_div_mul_left _ _ h]
  rw [read_and_sort b eps hx t ht hd, one_branch_returns_it b' hA hm t S G eps' T T' N L, any eps he, any eps' he']

/-- **4.** Turn the tag over once more in the branches where the ring `i` stands with nothing marked. The tags are tags as before, and `i` stands marked in every branch -/
theorem a_quiet_ring (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1) (t : Tags A c) (ht : ∀ j, Halves (t.at j).reads) (i : Fin m) :
    ∃ t' : Tags A c, t'.start = t.start ∧ (∀ j, Halves (t'.at j).reads) ∧ ∀ j β, (t'.at j).reads (i, β) = true := by
  obtain ⟨w, hw, ew⟩ := hA
  obtain ⟨κ, hκ⟩ := own_of hw
  let over : Own A := Own.andThen κ κ
  have ov : ∀ z : Seen A, phases (Seen.go over z).reads = fun q => -phases z.reads q := fun z => by
    have := on_phases over z.1
    rw [show over.word = (Own.andThen κ κ).word from rfl, andThen_word, hκ, ew] at this
    refine this.trans ?_
    rw [smul_mul_smul_comm, Complex.I_mul_I, Matrix.one_mul, smul_mulVec, one_mulVec]
    funext q; simp [Seen.reads]
  let u : Fin c → Own A := fun j => if (t.at j).reads (i, false) = true then t.turn j else Own.andThen (t.turn j) over
  have u1 : ∀ j, (t.at j).reads (i, false) = true → Seen.go (u j) t.start = t.at j := fun j h => by simp only [u, if_pos h]; rfl
  have u2 : ∀ j, ¬ (t.at j).reads (i, false) = true → (Seen.go (u j) t.start).reads = (Seen.go over (t.at j)).reads := fun j h => by
    simp only [u, if_neg h]
    show A.reads (A.run ((t.turn j).steps ++ over.steps) t.start.1) = _
    rw [run_app]; rfl
  have sg : ∀ j, ∃ s : ℂ, phases (Seen.go (u j) t.start).reads = s • phases (t.at j).reads := fun j => by
    by_cases h : (t.at j).reads (i, false) = true
    · exact ⟨1, by rw [u1 j h, one_smul]⟩
    · exact ⟨-1, by rw [u2 j h, ov]; funext q; simp⟩
  let t' : Tags A c := ⟨t.start, u, fun j j' ne => by
    obtain ⟨s, hs⟩ := sg j
    obtain ⟨s', hs'⟩ := sg j'
    rw [hs, hs', star_smul, smul_dotProduct, dotProduct_smul]
    have := t.apart j j' ne
    rw [show star (phases (t.at j).reads) ⬝ᵥ phases (t.at j').reads = 0 from this, smul_zero, smul_zero]⟩
  have at' : ∀ j, t'.at j = Seen.go (u j) t.start := fun _ => rfl
  have flip : ∀ j q, ¬ (t.at j).reads (i, false) = true → ∀ β, (Seen.go (u j) t.start).reads (q, β) = !(t.at j).reads (q, β) := fun j q h β => by
    have p := congrFun (ov (t.at j)) q
    rw [← u2 j h] at p
    simp only [phases] at p
    have g : ph ((Seen.go (u j) t.start).reads (q, false)) ((Seen.go (u j) t.start).reads (q, true)) = ph (!(t.at j).reads (q, false)) (!(t.at j).reads (q, true)) := by
      rw [p]; cases (t.at j).reads (q, false) <;> cases (t.at j).reads (q, true) <;> simp [ph]
    obtain ⟨g1, g2⟩ := ph_inj g
    cases β
    · exact g1
    · exact g2
  refine ⟨t', rfl, fun j q => ?_, fun j β => ?_⟩
  · rw [at']
    by_cases h : (t.at j).reads (i, false) = true
    · rw [u1 j h]; exact ht j q
    · rw [flip j q h, flip j q h, ht j q]
  · rw [at']
    by_cases h : (t.at j).reads (i, false) = true
    · rw [u1 j h]
      cases β
      · exact h
      · rw [← ht j i]; exact h
    · rw [flip j i h]
      cases β
      · simpa using h
      · rw [← ht j i]; simpa using h

end APFSib.ItsOwnStates.BranchTag
