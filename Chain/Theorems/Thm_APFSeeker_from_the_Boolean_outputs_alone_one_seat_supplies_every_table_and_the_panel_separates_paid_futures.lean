/-
name: APFSeeker_from_the_Boolean_outputs_alone_one_seat_supplies_every_table_and_the_panel_separates_paid_futures
title: From the Boolean outputs alone one seat supplies every table, and the panel separates paid futures
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The entrance to the construction without even the complex phase abbreviation, by a Boolean normalization of the reference and a simultaneous launch for every choice of experiment.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_fixed_billed_tests_recover_every_signed_count_and_distinguish_exactly_the_objects_at_the_clear_cut
import Definitions.Def_APFSeeker_S367_AllThePricesAdmittedFromOneSeat

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- The reference and every other ring turn together. Check only the four
reference settings. This avoids importing a phase conclusion from a larger conjunction. -/
theorem reference (o : Outs (n + 1)) : readAgainst (cknock o) = readAgainst o := by
  funext i
  obtain ⟨r,b⟩ := i
  cases h : o (0,false) <;> cases k : o (0,true) <;> cases b <;>
    simp [readAgainst, against, cknock, h, k]

theorem zero_reference (o : Outs (n + 1)) (a : o (0,false) = false) (b : o (0,true) = false) :
    place (readAgainst o) = o := by
  funext i
  obtain ⟨r,t⟩ := i
  refine Fin.cases ?_ (fun k => ?_) r
  · cases t <;> simp [place, a, b]
  · cases t <;> simp [place, readAgainst, against, a, b]

/-- Structural recursion as in Sib's common-knock lemma, using only the Boolean reference fact. -/
theorem simultaneous : ∀ {g h : ℕ} (w : Word Fr g h) (x : St g) (y : St h),
    Executes step w x y → Executes step w (cknock x.1, x.2) (cknock y.1, y.2)
  | _, _, Word.nil _, x, y, e => by
      have a : x = y := e
      subst y
      rfl
  | _, _, Word.cons (Fr.hold h) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨(cknock z.1, z.2), ⟨?_, fun i hi => ?_⟩, simultaneous w z y hw⟩
      · rw [hz]
        exact Prod.ext (holds_respect_the_common_knock h x.1).symm rfl
      · change readAgainst (cknock z.1) i = readAgainst (cknock x.1) i
        rw [reference, reference]
        exact hk i hi
  | _, _, Word.cons (Fr.draw o) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨(cknock z.1,z.2), ⟨?_,?_⟩, simultaneous w z y hw⟩
      · rw [hz]
      · change readAgainst (cknock x.1) o = true
        rw [reference]
        exact hk

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)

theorem normalize (o : Outs (n + 1)) (R : Finset (Rd n)) :
    Ct δ C n (o,R) = Ct δ C n (place (readAgainst o),R) := by
  have one : ∀ u, Ct δ C n (u,R) = Ct δ C n (cknock u,R) := by
    intro u
    funext w
    apply propext
    constructor
    · rintro ⟨⟨y,hy⟩,hb⟩
      exact ⟨⟨_,simultaneous w.2 _ _ hy⟩,hb⟩
    · rintro ⟨⟨y,hy⟩,hb⟩
      have h := simultaneous w.2 _ _ (simultaneous w.2 _ _ (simultaneous w.2 _ _ hy))
      simp only [four_common_knocks_are_none] at h
      exact ⟨⟨_,h⟩,hb⟩
  have iter : ∀ k : ℕ, Ct δ C n (o,R) = Ct δ C n (cknock^[k] o,R) ∧
      readAgainst (cknock^[k] o) = readAgainst o := by
    intro k
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (one _), (reference _).trans ih.2⟩
  obtain ⟨k,h0,h1⟩ := some_common_knocks_bring_a_ring_to_its_first_state o
  rw [← (iter k).2, zero_reference _ h0 h1]
  exact (iter k).1

variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)
include hC

theorem direct_profile (hd : 0 < δ) (j : Rd n) (x y : Bare m n) :
    prices δ j [reads m x] = prices δ j [reads m y] ↔ CtM m δ C n x.1 = CtM m δ C n y.1 := by
  rw [families δ hd]
  constructor
  · intro h
    have he : reads m x = reads m y := by
      funext i
      have hi := congrFun h i
      cases hx : reads m x i <;> cases hy : reads m y i <;> simp [oriented, hx, hy] at hi ⊢
    rw [what_can_follow_is_read_off_the_outputs, what_can_follow_is_read_off_the_outputs]
    change Ct δ C n (m.outs n x.1.1,x.1.2) = Ct δ C n (m.outs n y.1.1,y.1.2)
    unfold reads at he
    rw [normalize δ C (m.outs n x.1.1), normalize δ C (m.outs n y.1.1), he, x.2, y.2]
  · intro h
    have he : reads m x = reads m y :=
      funext fun i => each_reading_is_fixed m δ C hC n i x.1 y.1 h
    rw [he]

/-- Choose the same seat before any preparation, run, comparison or request.
The greatest price is attained on an actual execution of the complete word. -/
theorem common_source (n : ℕ) :
    ∃ x : Bare m n, reads m x = high n ∧
    ∀ (p : Outs n) (w : List (RMove n)) (e : Outs n),
      (∀ R, CtM m δ C n x.1 ⟨n,offered p w e R⟩ ↔ R ⊆ lastSet w e p) ∧
      (∃ y, Executes (stepM m) (offered p w e (lastSet w e p)) x.1 y ∧ y.2 = lastSet w e p) ∧
      IsGreatest {b : ℝ | ∃ R, CtM m δ C n x.1 ⟨n,offered p w e R⟩ ∧
        b = (calibration δ n (resource n ⟨n,offered p w e R⟩) : ℝ)} (cash δ w e p) := by
  obtain ⟨a,ha⟩ := m.every n (place (high n))
  let x : Bare m n := ⟨(a,∅),rfl⟩
  have start : reads m x = high n := by
    change readAgainst (m.outs n a) = high n
    rw [ha]
    funext i
    obtain ⟨r,b⟩ := i
    cases b <;> simp [readAgainst, place, high, against]
  refine ⟨x,start,?_⟩
  intro p w e
  let l := [fromSeat p] ++ path w e
  have eq : marked (doneTo l (readAgainst (m.outs n x.1.1))) = lastSet w e p := by
    change marked (doneTo l (reads m x)) = _
    unfold l
    rw [start, doneTo_append]
    change marked (doneTo (path w e) ((fromSeat p).act (fun _ => true))) = _
    rw [every_reading_is_reached_from_the_seat]
    rfl
  have ha : ∀ R, CtM m δ C n x.1 ⟨n, offered p w e R⟩ ↔ R ⊆ lastSet w e p := by
    intro R
    rw [← eq]
    exact APFAuditor.Fixed279.exactMenu m δ C hC l x.1 x.2 R
  have hr := the_completed_run m δ C hC l x.1 x.2
  dsimp only at hr
  rw [eq] at hr
  obtain ⟨⟨_,y,_,_,run,kept,_⟩,adm,_⟩ := hr
  have hcash : cash δ w e p =
      (calibration δ n (resource n ⟨n, offered p w e (lastSet w e p)⟩) : ℝ) := by
    unfold cash offered
    rw [bill, bill, testWord_draws, testWord_draws]
  refine ⟨ha, ⟨y, run, kept⟩, ⟨⟨_, adm, hcash⟩, ?_⟩⟩
  rintro b ⟨R, ok, rfl⟩
  rw [hcash]
  apply NNReal.coe_le_coe.mpr
  unfold offered
  rw [bill, bill, testWord_draws, testWord_draws]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card ((ha R).mp ok)) bot_le

end Seeker.Bill367
