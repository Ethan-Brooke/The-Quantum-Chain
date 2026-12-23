/-
name: APFAuditor_in_the_world_of_held_rings_with_every_record_kept_two_common_knocks_run_turn_every_output_over_change_no_reading_and_no_object_and_keep_and_cost_nothing_more
title: In the world of held rings, with every record kept, two common knocks run, turn every output over, change no reading and no object, and keep and cost nothing more
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (274), Closet branch auditor/274-9194a116, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. From any state, two common knocks run one after the other. Every output is turned over. Every reading against ring 0, and every
    record kept, is as it was.
 2. At the occupant's seat, after its whole family is drawn, sentences 1 to 4 and 9 of B06 hold and each ring stays held on its own
    outputs. The longer word runs there too, keeps the same records, and costs the same 2 n epsilon.
 3. What can follow the longer word is what runs from the state it ends at, with its records and the ones already kept inside the
    capacity.
note: In Sib's world of held rings only. That the longer word serves the family is not said. No bridge to the context of two modulators on file is made. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheCommonKnockAsAHoldDoneTwiceAndTheWordThatDrawsEverythingAndThenTurnsTwice
import Theorems.Thm_APFSib_with_none_left_out_no_member_of_a_joint_group_is_on_the_occupants_own_list_nothing_is_held_on_a_recorded_distinction_and_each_ring_stays_held_on_its_own_outputs
import Definitions.Def_APFSib_WhatATaskReadsOnStatesAndTheHalfTurnOfOneRingAgainstRingNought

set_option autoImplicit false

namespace APFAuditor.Reentry274

open APFPaper1.Continuation APFB06 APFB06.SentenceBySentence

open APFSib.HeldRingWorld APFSib.Basement APFSib.NoneLeftOutOnTheChain

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

theorem doesKnock (n : ℕ) (x : St n) :
    step n n (Fr.hold (knock n)) x (cknock x.1,x.2) := by
  constructor
  · refine Prod.ext ?_ rfl
    change cknock x.1 = (knock n).act x.1
    funext i
    obtain ⟨r,b⟩ := i
    cases b <;> rfl
  · intro i _
    exact congrFun (read_against_one_more_ring_the_common_knock_changes_nothing x.1).1 i

theorem doesTwice (n : ℕ) (x : St n) :
    Executes step (twice n) x (after n x) ∧ drawn (twice n) = ∅ ∧
      (∀ o, (after n x).1 o = !x.1 o) ∧ readAgainst (after n x).1 = readAgainst x.1 ∧
      (after n x).2 = x.2 := by
  refine ⟨⟨_, doesKnock n x, _, doesKnock n (cknock x.1,x.2), rfl⟩, rfl,
    two_common_knocks_turn_every_output_over x.1, ?_, rfl⟩
  exact (read_against_one_more_ring_the_common_knock_changes_nothing (cknock x.1)).1.trans
    (read_against_one_more_ring_the_common_knock_changes_nothing x.1).1

theorem deterministic : ∀ {n m : ℕ} (w : Word Fr n m) (x : St n) (y z : St m),
    Executes step w x y → Executes step w x z → y = z
  | _,_, Word.nil _, _,_,_, h,k => Eq.trans (Eq.symm h) k
  | _,_, Word.cons (Fr.hold _) w, x,y,z, h,k => by
    obtain ⟨a,⟨ha,_⟩,u⟩ := h
    obtain ⟨b,⟨hb,_⟩,v⟩ := k
    rw [ha] at u
    rw [hb] at v
    exact deterministic w _ y z u v
  | _,_, Word.cons (Fr.draw _) w, x,y,z, h,k => by
    obtain ⟨a,⟨ha,_⟩,u⟩ := h
    obtain ⟨b,⟨hb,_⟩,v⟩ := k
    rw [ha] at u
    rw [hb] at v
    exact deterministic w _ y z u v

theorem unionKeys {n h m : ℕ} (w : Word Fr n h) (u : Word Fr h m) (k : ℕ) :
    keptByFragments (Rec := Rec) keptFrag k (w.append u) =
    keptByFragments (Rec := Rec) keptFrag k w ∪ keptByFragments (Rec := Rec) keptFrag k u := by
  induction w with
  | nil => simp [Word.append, keptByFragments]
  | cons f w ih => simp [Word.append, keptByFragments, ih, Finset.union_assoc]

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ n, eps * (2 * n : ℕ) ≤ C n)

theorem suffix {n h : ℕ} (w : Word Fr n n) (x y : St n) (run : Executes step w x y)
    (u : Word Fr n h) :
    Ct eps C n x ⟨h, w.append u⟩ ↔
    (∃ z, Executes step u y z) ∧
      calibration eps n (resource n ⟨n,w⟩ ∪ resource n ⟨h,u⟩) ≤ C n := by
  change ((∃ z, Executes step (w.append u) x z) ∧
    calibration eps n (keptByFragments (Rec := Rec) keptFrag n (w.append u)) ≤ C n) ↔ _
  rw [unionKeys]
  apply and_congr_left'
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨b,r,t⟩ := (executes_append _ _ _ _ _).1 hz
    rw [deterministic w x b y r run] at t
    exact ⟨z,t⟩
  · rintro ⟨z,t⟩
    exact ⟨z,(executes_append _ _ _ _ _).2 ⟨y,run,t⟩⟩

theorem onFullTrial (n : ℕ) (hn : 1 ≤ n) :
    Sentences1To4 step resource (calibration eps) C (D eps C hC) protocols (J eps C hC) (actualJoint eps C hC)
      ⟨n, occupant eps C hC n⟩ (whole n) ∧
    Sentence9 (Record := Rec) step resource (calibration eps) C (D eps C hC) protocols keptFrag (sufficient eps C hC)
      (uses eps C hC) (fun _ _ => True) ⟨n, occupant eps C hC n⟩ (whole n) ∧
    ∃ y : St n, Executes step (drawAll (Finset.univ : Finset (Rd n)).toList) (seat n) y ∧
      y.2 = Finset.univ ∧ (∀ p, HeldOnD (fun (i : Fin (n+1) × Bool) (x : St n) => x.1 i)
        (fun (o : Rd n) x => readAgainst x.1 o = true) y.2 (after n) p y) ∧
      Executes step (paid n) (seat n) (after n y) ∧
      APFB01.physicalClass (Ct eps C n) (after n y) = APFB01.physicalClass (Ct eps C n) y ∧
      resource n ⟨n,paid n⟩ = resource n (whole n).val ∧
      calibration eps n (resource n ⟨n,paid n⟩) = eps * (2 * n : ℕ) ∧
      Ct eps C n (seat n) ⟨n,paid n⟩ ∧
      ∀ (h : ℕ) (u : Word Fr n h), Ct eps C n (seat n) ⟨h,(paid n).append u⟩ ↔
        (∃ z, Executes step u (after n y) z) ∧
        calibration eps n (resource n (whole n).val ∪ resource n ⟨h,u⟩) ≤ C n := by
  obtain ⟨y,hy,fields⟩ := drawAll_runs (Finset.univ : Finset (Rd n)).toList (seat n)
    (fun o _ => congrFun (every_combination_is_held fun _ => true) o)
  have go : Executes step (paid n) (seat n) (after n y) :=
    (executes_append _ _ _ _ _).2 ⟨y,hy,(doesTwice n y).1⟩
  have keys : resource n ⟨n,paid n⟩ = resource n (whole n).val := by
    change keptByFragments (Rec := Rec) keptFrag n ((drawAll _).append (twice n)) = _
    rw [unionKeys]
    have emp : keptByFragments (Rec := Rec) keptFrag n (twice n) = ∅ := by
      rw [kept_is_drawn,(doesTwice n y).2.1,Finset.image_empty]
    rw [emp,Finset.union_empty]
    rfl
  have bill : calibration eps n (resource n ⟨n,paid n⟩) = eps * (2 * n : ℕ) := by
    rw [keys, the_whole_reading_costs_two_epsilon_a_ring]
  refine ⟨sentences_1_to_4 eps C hC n hn,sentence_9 eps C hC n,y,hy,?_,?_,go,?_,keys,bill,
    ⟨⟨after n y,go⟩,bill.le.trans (hC n)⟩,?_⟩
  · apply Finset.eq_univ_of_forall
    intro o
    exact what_is_drawn_stays _ _ _ rfl hy o (Or.inl (by simp [drawn_drawAll]))
  · intro p
    apply every_ring_stays_held_on_its_own_outputs
    intro i _
    rw [fields]
    exact congrFun (every_combination_is_held fun _ => true) i
  · exact (the_common_knock_is_not_told eps C n (cknock y.1,y.2)).trans
      (the_common_knock_is_not_told eps C n y)
  · intro h u
    rw [suffix eps C _ _ _ go u,keys]

end APFAuditor.Reentry274
