/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_named_fourth_address_write_and_read_keep_the_whole_original_task
title: A new retained fourth-address answer on the original served trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Before117.extraAddress and the original TiedGrid make and read.
status: Original supplied world, either named preparation and either prescribed outward depth.
statement: An initially blank positive entry is written and read back on the onward history. The entire original task is served and the extended history spends exactly four addresses including the read. Every subsequent admission includes the spent keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_named_original_preparations_leave_the_probe_entry_blank_before_making
import Theorems.Thm_APFSeeker_the_fourth_address_records_and_rereads_the_native_answer
import Theorems.Thm_APFSeeker_on_the_named_trial_the_fourth_key_is_sharp_for_bounded_second_motion_and_the_gain_criterion_is_exact_at_all_lengths

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Reuse116 (prefixWord depth finish)
open Seeker.Before117 (named117 extraAddress)
open Seeker.Radius102 (test probeKey elapsed)
open Seeker.Coupling (height)
open Seeker.Record119 (read bit)

namespace Seeker.Whole119

private theorem later (C : NNReal) {x z : Room} (p : Word Fr gTwo gTwo)
    (run : Executes step p x z) {t : Ctx} (u : Word Fr gTwo t) :
    InClass C gTwo x ⟨t,p.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (charge p ∪ charge u) ≤ cap C gTwo := by
  constructor
  · rintro ⟨⟨v,both⟩,budget⟩
    obtain ⟨m,pre,tail⟩ := (executes_append step _ _ _ _).mp both
    have e := (Seeker.Pair083.reached83 p pre).symm.trans (Seeker.Pair083.reached83 p run)
    subst m
    change calibration gTwo (charge (p.append u)) ≤ cap C gTwo at budget
    exact ⟨⟨v,tail⟩, by simpa only [charge_append] using budget⟩
  · rintro ⟨⟨v,tail⟩,budget⟩
    refine ⟨⟨v,(executes_append step _ _ _ _).mpr ⟨z,run,tail⟩⟩,?_⟩
    change calibration gTwo (charge (p.append u)) ≤ cap C gTwo
    rwa [charge_append]

/-- The witness and its whole read are on the same trial, starting before the
original serving word. The two prior books are blank at the selected key. -/
theorem named119 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧
      ∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
    ∃ q : V3, height q = elapsed (depth b .onward) .first ∧
      let k := probeKey .first q
      let w : Word Fr gTwo gTwo := test .first q
      let p := ((prefixWord b .onward).append w).append (read q)
      k ∉ keys ∧
      (∀ r, bit q (finish b r y) = false ∧ ¬ ∃ v, Executes step (read q) (finish b r y) v) ∧
      (¬ ∃ v, Executes step w (finish b .recover y) v) ∧
      (¬ ∃ v, Executes step (((prefixWord b .recover).append w).append (read q)) x v) ∧
      charge p = insert k keys ∧ (∀ ε, bill86 ε p = 4*ε) ∧
      (InClass C gTwo x ⟨gTwo,p⟩ ↔ 4 ≤ cap C gTwo) ∧
      ∃ z, Executes step w (finish b .onward y) z ∧ bit q z = true ∧
        Executes step (read q) z z ∧ Executes step w z z ∧ Executes step p x z ∧ satisfies C hr z ∧
        (∀ n, let v := p.append (Record119.reads q n)
              Executes step v x z ∧ charge v = insert k keys ∧
              (∀ ε, bill86 ε v = 4*ε) ∧ (InClass C gTwo x ⟨gTwo,v⟩ ↔ 4 ≤ cap C gTwo)) ∧
        ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,p.append u⟩ ↔
          (∃ v, Executes step u z v) ∧ calibration gTwo (insert k keys ∪ charge u) ≤ cap C gTwo := by
  intro x y
  obtain ⟨present,member,ad,run,full,routes,_⟩ := named117 C hc hr side b m
  refine ⟨present,member,ad,run,full,fun r => ?_,?_⟩
  · obtain ⟨go,ok,met,paid,price,_⟩ := routes r
    exact ⟨go,ok,met,paid,price⟩
  obtain ⟨q,high,outside,_,bills,⟨z,made,met,premade⟩,no,_⟩ :=
    extraAddress C hc hr run ad full b
  let k := probeKey .first q
  let w : Word Fr gTwo gTwo := test .first q
  let p := ((prefixWord b .onward).append w).append (read q)
  obtain ⟨lit,reread⟩ := Record119.afterWrite q made
  have hist : Executes step p x z :=
    (executes_append step _ _ _ _).mpr ⟨z,premade,reread⟩
  have spent : charge ((prefixWord b .onward).append w) = insert k keys := (bills .onward).1
  have paid : charge p = insert k keys := by
    change charge (((prefixWord b .onward).append w).append (read q)) = _
    rw [charge_append,spent,Record119.readCharge]
    ext a
    simp [k]
  have four : calibration gTwo (insert k keys) = 4 := by
    have h := (bills .onward).2 1
    change 1 * calibration gTwo (charge ((prefixWord b .onward).append w)) = 4 * 1 at h
    simpa only [one_mul,mul_one,spent] using h
  refine ⟨q,high,outside,?_,no,?_,paid,?_,?_,z,made,lit,reread,(Record119.makeAgain q made).2,
    hist,met,?_,?_⟩
  · intro r
    have blank := Fresh119.namedBlank m b r q
    refine ⟨blank,?_⟩
    rintro ⟨v,hv⟩
    have h := ((Record119.readIff q _ v).mp hv).1
    exact Bool.noConfusion (blank.symm.trans h)
  · rintro ⟨v,hv⟩
    obtain ⟨t,both,_⟩ := (executes_append step _ _ _ _).mp hv
    obtain ⟨s,back,attempt⟩ := (executes_append step _ _ _ _).mp both
    have same := (Seeker.Pair083.reached83 _ back).symm.trans
      (Seeker.Pair083.reached83 _ (routes .recover).1)
    subst s
    exact no ⟨t,attempt⟩
  · intro ε
    change ε * calibration gTwo (charge p) = 4*ε
    rw [paid,four,mul_comm]
  · change ((∃ v, Executes step p x v) ∧ calibration gTwo (charge p) ≤ cap C gTwo) ↔ _
    rw [paid,four]
    exact and_iff_right ⟨z,hist⟩
  · intro n v
    have runV : Executes step v x z := (executes_append step _ _ _ _).2
      ⟨z,hist,(Record119.readsIff q n z z).2 ⟨lit,rfl⟩⟩
    have paidV : charge v = insert k keys := by
      change charge (p.append (Record119.reads q n)) = _
      rw [charge_append,paid,Record119.readsCharge]
      ext a
      simp [k]
    refine ⟨runV,paidV,?_,?_⟩
    · intro ε
      change ε * calibration gTwo (charge v) = 4*ε
      rw [paidV,four,mul_comm]
    · change ((∃ t, Executes step v x t) ∧ calibration gTwo (charge v) ≤ cap C gTwo) ↔ _
      rw [paidV,four]
      exact and_iff_right ⟨z,runV⟩
  · intro t u
    simpa only [paid] using later C p hist u

end Seeker.Whole119
