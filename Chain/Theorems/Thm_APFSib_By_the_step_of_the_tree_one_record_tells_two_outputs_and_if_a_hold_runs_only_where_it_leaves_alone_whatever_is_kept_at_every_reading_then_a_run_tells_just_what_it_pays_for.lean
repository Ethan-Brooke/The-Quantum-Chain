/-
name: APFSib_By_the_step_of_the_tree_one_record_tells_two_outputs_and_if_a_hold_runs_only_where_it_leaves_alone_whatever_is_kept_at_every_reading_then_a_run_tells_just_what_it_pays_for
title: By the step of the tree one record tells two outputs, and if a hold runs only where it leaves alone whatever is kept at every reading then a run tells just what it pays for
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the kept record tested (Closet sib/Research/The_kept_record_tested_2026-12-23), 23 December 2026, 19:20. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 each_goes_by_what_is_read, it_keeps_one_record, one_record_for_two_outputs, carries_reads, carries_bijective, marked_on, what_a_run_tells_is_what_it_pays_for.
note: Which of the two the installed sentence means is for the author. The sentence on a kept record stays in the count (BASIS 74). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AStepThatWipesEveryRecordAndOneThatARecordStopsAndOneThatLeavesAloneWhateverIsKept
import Theorems.Thm_APFSib_K2_with_a_fixed_reference_and_K3_with_the_circle_exact_hold_for_any_step_of_the_rebuilt_occupant_that_does_the_plain_things_and_goes_by_what_is_read_and_what_is_kept

set_option autoImplicit false

namespace APFSib.AnyStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

variable (M : Made)

theorem each_goes_by_what_is_read : GoesByWhatIsRead (wiping M) ∧ GoesByWhatIsRead (stopping M) ∧ GoesByWhatIsRead (leavingAlone M) := by
  have e' : ∀ {g} (a : Hold (g + 1)) (x x' : StM M g), readAgainst (M.outs g x.1) = readAgainst (M.outs g x'.1) →
      readAgainst (M.outs _ (M.act _ a x.1)) = readAgainst (M.outs _ (M.act _ a x'.1)) := fun a x x' hr => by
    rw [M.acts, M.acts]; exact holds_read_alike a _ _ hr
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro g h f x x' y hr hk r
    cases f with
    | hold a => ?_
    | draw o => exact ⟨(x'.1, insert o x'.2), ⟨rfl, by rw [← hr]; exact r.2⟩, by rw [r.1]; exact hr, by rw [r.1, ← hk]⟩
  · exact ⟨_, rfl, by rw [show y = _ from r]; exact e' a x x' hr, by rw [show y = _ from r]⟩
  · exact ⟨_, ⟨rfl, hk ▸ r.2⟩, by rw [r.1]; exact e' a x x' hr, by rw [r.1]⟩
  · exact ⟨_, ⟨rfl, fun o ho => r.2 o (hk ▸ ho)⟩, by rw [r.1]; exact e' a x x' hr, by rw [r.1]; exact hk⟩

/-- **It keeps one record.** -/
theorem it_keeps_one_record : resource 1 ⟨1, drawThenKnock⟩ = {recOf ((0, false) : Rd 1)} := by
  ext a; simp [resource, drawThenKnock, holdsOf, after, keptByFragments, keptFrag]

/-- **5. By the tree's wording one record stands for two outputs.** The word runs from just one reading of the ring: first output marked, second not.
By `leavingAlone` it never runs, since a knock does not leave the first output alone. -/
theorem one_record_for_two_outputs (x : StM M 1) (hx : x.2 = ∅) :
    ((∃ y, Executes (stepM M) drawThenKnock x y) ↔ readAgainst (M.outs 1 x.1) (0, false) = true ∧ readAgainst (M.outs 1 x.1) (0, true) = false) ∧
      ¬ ∃ y, Executes (leavingAlone M).R drawThenKnock x y := by
  have kn : ∀ q : Outs 2, readAgainst ((lift (holdOf (RMove.knock (0 : Fin 1)))).act q) (0, false) = !(readAgainst q (0, true)) := fun q => by
    rw [a_lifted_hold_acts_on_the_readings]; simp [holdOf, Hold.act, mono]
  constructor
  · constructor
    · rintro ⟨y, z, ⟨rz, rm⟩, z2, ⟨r2, r3⟩, -⟩
      refine ⟨rm, ?_⟩
      have h := r3 (0, false) (by rw [rz]; exact Finset.mem_insert_self _ _)
      rw [r2] at h
      simp only [M.acts] at h
      rw [kn, rz] at h
      change (!(readAgainst (M.outs 1 x.1) (0, true))) = readAgainst (M.outs 1 x.1) (0, false) at h
      rw [rm] at h; simpa using h
    · rintro ⟨h1, h2⟩
      refine ⟨_, (x.1, insert (0, false) x.2), ⟨rfl, h1⟩, (M.act 1 _ x.1, insert (0, false) x.2), ⟨rfl, fun o ho => ?_⟩, rfl⟩
      rw [hx] at ho
      have : o = (0, false) := by simpa using ho
      subst this
      show readAgainst (M.outs 1 (M.act 1 _ x.1)) (0, false) = readAgainst (M.outs 1 x.1) (0, false)
      rw [M.acts, kn, h1, h2]; rfl
  · rintro ⟨y, z, ⟨rz, rm⟩, z2, ⟨r2, r3⟩, -⟩
    have h := r3 (0, false) (by rw [rz]; exact Finset.mem_insert_self _ _) (place fun _ => true)
    rw [kn, every_combination_is_held] at h
    exact absurd h (by decide)

theorem carries_reads {g : ℕ} (h : Hold (g + 1)) (q : Outs (g + 1)) : readAgainst (h.act q) = carries h (readAgainst q) :=
  holds_read_alike h _ _ (by rw [every_combination_is_held])

/-- No two readings are carried to one. -/
theorem carries_bijective {g : ℕ} (h : Hold (g + 1)) : Function.Bijective (carries h) := by
  have onto : Function.Surjective (carries h) := by
    intro p
    obtain ⟨π, t, hm⟩ := mono_is_rearr h.σ h.b h.c
    refine ⟨readAgainst fun x => xor (place p (π.symm x)) (t (π.symm x)), ?_⟩
    rw [← carries_reads]
    have : h.act (fun x => xor (place p (π.symm x)) (t (π.symm x))) = place p := by
      show mono h.σ h.b h.c _ = _
      rw [← hm]; funext y; simp [rearr]
    rw [this, every_combination_is_held]
  exact ⟨Finite.injective_iff_surjective.2 onto, onto⟩

theorem marked_on (g : ℕ) (K : Finset (Rd g)) [DecidablePred fun p : Outs g => ∀ o ∈ K, p o = true] :
    2 ^ K.card * (Finset.univ.filter fun p : Outs g => ∀ o ∈ K, p o = true).card = 2 ^ Fintype.card (Rd g) := by
  classical
  have : (Finset.univ.filter fun p : Outs g => ∀ o ∈ K, p o = true) = Fintype.piFinset fun o => if o ∈ K then {true} else Finset.univ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun o => ?_
    by_cases h : o ∈ K <;> simp [h]
  rw [this, Fintype.card_piFinset]
  have e : ∀ o : Rd g, (if o ∈ K then ({true} : Finset Bool) else Finset.univ).card = if o ∈ K then 1 else 2 := fun o => by
    by_cases h : o ∈ K <;> simp [h]
  rw [Finset.prod_congr rfl fun o _ => e o, Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, one_mul]
  rw [← pow_add]; congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Rd g))) (fun o => o ∈ K)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at h1
  exact h1

/-- **6. With a hold that leaves alone whatever is kept, what a run tells is what it pays for.** Take any word. Either no reading lets it run, or
the readings that do are one in two for each record kept, no fewer: all of them, over two to the number of records. -/
theorem what_a_run_tells_is_what_it_pays_for : ∀ {g h : ℕ} (w : Word Fr g h) (K : Finset (Rd g)) (S : Finset (Outs g)),
    (∀ p, p ∈ S ↔ startsFrom M w K p) → S = ∅ ∨ 2 ^ (K ∪ drawn w).card * S.card = 2 ^ Fintype.card (Rd g)
  | g, _, Word.nil _, K, S, hS => by
      classical
      right
      have : S = Finset.univ.filter fun p : Outs g => ∀ o ∈ K, p o = true := by
        ext p; rw [hS, Finset.mem_filter]
        refine ⟨fun h => ⟨Finset.mem_univ _, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
        obtain ⟨x, hx⟩ := M.every g (place p)
        exact ⟨(x, K), rfl, by rw [hx, every_combination_is_held], _, rfl⟩
      rw [this, show K ∪ drawn (Word.nil g : Word Fr g g) = K from Finset.union_empty K]
      exact marked_on g K
  | g, _, Word.cons (Fr.draw o) w, K, S, hS => by
      classical
      have key : ∀ p, p ∈ S ↔ startsFrom M w (insert o K) p := fun p => by
        rw [hS]
        constructor
        · rintro ⟨h1, x, hx, hr, y, z, ⟨r1, r2⟩, t⟩
          refine ⟨fun o' ho' => ?_, z, by rw [r1, ← hx], by rw [r1]; exact hr, y, t⟩
          rcases Finset.mem_insert.1 ho' with rfl | h'
          · rw [← hr]; exact r2
          · exact h1 o' h'
        · rintro ⟨h1, x, hx, hr, y, t⟩
          refine ⟨fun o' ho' => h1 o' (Finset.mem_insert_of_mem ho'), (x.1, K), rfl, hr, y, x, ⟨Prod.ext rfl hx, ?_⟩, t⟩
          show readAgainst (M.outs g x.1) o = true
          rw [hr]; exact h1 o (Finset.mem_insert_self _ _)
      have := what_a_run_tells_is_what_it_pays_for w (insert o K) S key
      rwa [show insert o K ∪ drawn w = K ∪ drawn (Word.cons (Fr.draw o) w) from by
        show _ = K ∪ insert o (drawn w); rw [Finset.insert_union, Finset.union_insert]] at this
  | g, _, Word.cons (Fr.hold a) w, K, S, hS => by
      classical
      by_cases hK : ∀ o ∈ K, ∀ q : Outs (g + 1), readAgainst (a.act q) o = readAgainst q o
      · have cK : ∀ o ∈ K, ∀ p : Outs g, carries a p o = p o := fun o ho p => by
          unfold carries; rw [hK o ho, every_combination_is_held]
        have key : ∀ p, p ∈ S.image (carries a) ↔ startsFrom M w K p := fun p => by
          rw [Finset.mem_image]
          constructor
          · rintro ⟨q, hq, rfl⟩
            obtain ⟨h1, x, hx, hr, y, z, ⟨r1, r2⟩, t⟩ := (hS q).1 hq
            refine ⟨fun o ho => by rw [cK o ho]; exact h1 o ho, z, by rw [r1]; exact hx, ?_, y, t⟩
            rw [r1]; show readAgainst (M.outs g (M.act g a x.1)) = _
            rw [M.acts, carries_reads, hr]
          · rintro ⟨h1, x, hx, hr, y, t⟩
            obtain ⟨q, rfl⟩ := (carries_bijective a).2 p
            refine ⟨q, (hS q).2 ⟨fun o ho => by rw [← cK o ho q]; exact h1 o ho, ?_⟩, rfl⟩
            obtain ⟨x0, hx0⟩ := M.every g (place q)
            have r0 : readAgainst (M.outs g x0) = q := by rw [hx0, every_combination_is_held]
            have same : readAgainst (M.outs g x.1) = readAgainst (M.outs g (M.act g a x0)) := by rw [hr, M.acts, carries_reads, r0]
            obtain ⟨y', t'⟩ := (followed_alike (leavingAlone M) (each_goes_by_what_is_read M).2.2 w x (M.act g a x0, K) same hx).1 ⟨y, t⟩
            exact ⟨(x0, K), rfl, r0, y', _, ⟨rfl, hK⟩, t'⟩
        have := what_a_run_tells_is_what_it_pays_for w K _ key
        rw [Finset.image_eq_empty, Finset.card_image_of_injective _ (carries_bijective a).1] at this
        exact this
      · left
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨-, x, hx, -, y, z, r, -⟩ := (hS p).1 hp
        exact hK (hx ▸ r.2)
  termination_by _ _ w => sizeOf w

end APFSib.AnyStep
