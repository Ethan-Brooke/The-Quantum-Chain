/-
name: APFSEO_From_one_and_the_same_paid_service_all_sixteen_patterns_of_the_two_rings_outputs_can_be_reached_by_free_words_with_the_whole_task_and_its_bill_kept
title: From one and the same paid service all sixteen patterns of the two rings outputs can be reached by free words, with the whole task and its bill kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Which relation does the original service protect?" (Closet apf-seo/mobius-served-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. in_service, retain_paid, empty_alone, named_start: the common turn and one ring's turn after the service, on both original launches.
 2. native_control, reversed_by_spin, sign_eq: the native knock of one ring changes the tie too, at the same whole bill.
 3. not_a_side, cannot_preserve: the tie is no side of the original task, and no rule can keep it through all free words that keep the service.
 4. all_destinations, from_named_service: every pattern.
 5. begin_here, extend_wire, alternatives, orbit_closed, paid_lit, paid_tracks: the steps.
note: So the service leaves room both for a common turn and for a turn of one ring. That each such word is one that the world serves is not shown. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OutputsThatCanBeReachedAfterAPaidServiceByAFreeWord
import Theorems.Thm_APFSEO_Of_one_ring_alone_no_question_but_a_constant_is_kept_through_its_own_turns_and_of_the_two_drives_alone_every_kept_question_is_whether_they_agree
import Definitions.Def_APFSEO_AQuestionOfOneRingsOutputsAndAQuestionOfTwoDrives

set_option autoImplicit false

namespace ServedStudy

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy

open Seeker.Prediction312 (respects)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem paid_lit (p : paid C hr x w s) : lit s.2 = true := by
  have h := p.2.2.1.2.1
  exact (Bool.and_eq_true _ _).mpr ⟨h 0,h 1⟩

theorem paid_tracks (p : paid C hr x w s) : tracks s.2 (raw s.2) := by
  have h := p.2.2.1.2.2
  let r := ringsOf s.2 (h 0) (h 1)
  have t : tracks s.2 (ofMarks.outs 1 r) := ⟨r,⟨h 0,h 1,rfl⟩,rfl⟩
  rw [raw_out _ _ t]
  exact t

theorem empty_alone (f : Lead) : charge (wireAt (gate f)) = ∅ := by
  change (APFMark.Words.keptFrag WireCheck.G WireCheck.G WireCheck.G
    (.wire WireCheck.G (gate f))).map (inrE gTwo) ∪ ∅ = _
  rw [no_charge,Finset.map_empty,Finset.empty_union]

theorem retain_paid (p : paid C hr x w s) (f : Lead) (o : PairState)
    (h : tracks (runAt (gate f) s).2 o) :
    paid C hr x (w.append (wireAt (gate f))) (runAt (gate f) s) := by
  have d : ∀ i, value ((runAt (gate f) s).2.1 i) = true := by
    intro i
    change value ((runWire WireCheck.G.dims (gate f) s.2).1 i) = true
    rw [listed_fixed]
    exact p.2.2.1.2.1 i
  have a := applyWire (weaken p) (gate f) d
  obtain ⟨_,⟨h0,h1,_⟩,_⟩ := h
  refine ⟨a.1,a.2.1,⟨a.2.2.1,d,?_⟩,a.2.2.2⟩
  intro j
  fin_cases j
  · exact h0
  · exact h1

theorem in_service (p : paid C hr x w s) :
    paid C hr x (w.append (wireAt (gate bothWire))) (runAt (gate bothWire) s) ∧
    tied (raw (runAt (gate bothWire) s).2) = tied (raw s.2) ∧
    paid C hr x (w.append (wireAt (gate knockSecondWire))) (runAt (gate knockSecondWire) s) ∧
    tied (raw (runAt (gate knockSecondWire) s).2) = !tied (raw s.2) := by
  have t := paid_tracks p
  have h := paid_lit p
  have a := joint_tracks _ _ t h
  have b := data_tracks _ _ t h
  exact ⟨retain_paid p _ _ a,(congrArg tied (raw_out _ _ a)).trans (tie_fixed _),
    retain_paid p _ _ b,(congrArg tied (raw_out _ _ b)).trans (intervention_changes_tie _)⟩

theorem named_start (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    paid C (respects hc) (start site b named83) serveThenSettle89 (afterService89 named83) := by
  obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := Seeker.Certain316.named C hc b
  exact p

theorem sign_eq (s : Room) (i : Fin 2) :
    driveAt i (raw s.2) = decide ((signAt s i).1 = (signAt s i).2) := by
  fin_cases i <;> rfl

theorem reversed_by_spin (a : Signs) :
    decide ((spin a).1 = (spin a).2) = !decide (a.1 = a.2) := by
  obtain ⟨a,b⟩ := a
  cases a <;> cases b <;> rfl

/-- Void's control with the native first knock. This theorem asserts
    unchanged whole price and does not assume an empty isolated charge. -/
theorem native_control (p : paid C hr x w s) :
    paid C hr x (w.append (nativeWord 0)) (after 0 s) ∧
    tied (raw (after 0 s).2) = !tied (raw s.2) := by
  refine ⟨turnPaid p 0,?_⟩
  unfold tied
  rw [sign_eq,sign_eq,sign_eq,sign_eq,signTurn s p.2.2.1.2.2 0,signOther s 0 1 (by decide),reversed_by_spin]
  cases a : decide ((signAt s 0).1 = (signAt s 0).2) <;>
    cases b : decide ((signAt s 1).1 = (signAt s 1).2) <;> rfl

/-- The original mark-side task domain does not contain even a function which
    agrees with the live tie only on the two endpoints at issue. -/
theorem not_a_side (p : paid C hr x w s) (D : Memory → Bool) (hd : APFMark.Words.Delta twoModulators D) :
    ¬ (D s.2 = tied (raw s.2) ∧ D (justData s.2) = tied (raw (justData s.2))) := by
  obtain ⟨i,rfl⟩ := hd
  rintro ⟨h,k⟩
  have a := data_tracks _ _ (paid_tracks p) (paid_lit p)
  have b : tied (raw (justData s.2)) = !tied (raw s.2) :=
    (congrArg tied (raw_out _ _ a)).trans (intervention_changes_tie _)
  have c : tied (raw (justData s.2)) = tied (raw s.2) :=
    k.symm.trans ((gate_side knockSecondWire s.2 i).trans h)
  rw [c] at b
  cases e : tied (raw s.2) <;> simp [e] at b

/-- For an admitted prefix, any rule fixing its current tie through all
    empty-charge paid suffixes contradicts an executed original instance. -/
theorem cannot_preserve (p : paid C hr x w s) :
    ¬ (∀ (v : Local) (u : Room), Executes step v s u → charge v = ∅ →
      paid C hr x (w.append v) u → tied (raw u.2) = tied (raw s.2)) := by
  intro H
  obtain ⟨_,_,a,b⟩ := in_service p
  have c := H (wireAt (gate knockSecondWire)) (runAt (gate knockSecondWire) s)
    ⟨_,⟨trivial,rfl⟩,rfl⟩ (empty_alone _) a
  rw [c] at b
  cases e : tied (raw s.2) <;> simp [e] at b

theorem begin_here (p : paid C hr x w s) : destination C hr x s w (raw s.2) := by
  refine ⟨.nil gTwo,s,rfl,rfl,?_,rfl⟩
  rw [Word.append_nil]
  exact p

theorem extend_wire (u : Room) (v : Local) (e : Executes step v s u) (c : charge v = ∅)
    (f : Lead) (b : paid C hr x ((w.append v).append (wireAt (gate f))) (runAt (gate f) u)) :
    destination C hr x s w (raw (runAt (gate f) u).2) := by
  rw [Word.append_assoc] at b
  refine ⟨v.append (wireAt (gate f)),_,?_,?_,b,rfl⟩
  · exact (executes_append step _ _ _ _).mpr ⟨_,e,_,⟨trivial,rfl⟩,rfl⟩
  · rw [charge_append,c,empty_alone,Finset.empty_union]

theorem alternatives (o : PairState) (h : destination C hr x s w o) :
    destination C hr x s w (advance o) ∧ destination C hr x s w (RingExperiment.turn.act o) := by
  obtain ⟨v,u,e,c,p,rfl⟩ := h
  have k := paid_tracks p
  have l := paid_lit p
  obtain ⟨a,_,b,_⟩ := in_service p
  constructor
  · rw [← raw_out _ _ (joint_tracks _ _ k l)]
    exact extend_wire u v e c _ a
  · rw [← raw_out _ _ (data_tracks _ _ k l)]
    exact extend_wire u v e c _ b

theorem orbit_closed (P : PairState → Prop) (g : PairState → PairState)
    (act : ∀ o, P o → P (g o)) (four : ∀ o, g (g (g (g o))) = o)
    (o : PairState) : P (g o) ↔ P o := by
  refine ⟨?_,act o⟩
  intro h
  have k := act _ (act _ (act _ h))
  rwa [four] at k

/-- All four raw gates can be set on alternative continuations of the very
    same paid history, with empty standalone support for each added word. -/
theorem all_destinations (p : paid C hr x w s) : ∀ o, destination C hr x s w o := by
  classical
  let P := destination C hr x s w
  have a := orbit_closed P advance (fun o h => (alternatives o h).1)
    (fun o => APFSib.HeldRingWorld.four_common_knocks_are_none o)
  have b := orbit_closed P RingExperiment.turn.act (fun o h => (alternatives o h).2)
    (fun o => TwoRingStudy.second_inverse o)
  let f := fun o => decide (P o)
  have same := only_constant f
    (fun o => by unfold f; simp only [a o])
    (fun o => by unfold f; simp only [b o])
  intro o
  have e : f o = f (raw s.2) := (same o).trans (same _).symm
  exact of_decide_eq_true (e.trans (decide_eq_true (show P (raw s.2) from begin_here p)))

theorem from_named_service (C : NNReal) (hc : 1 ≤ C) (b : Bool) (o : PairState) :
    destination C (respects hc) (start site b named83) (afterService89 named83) serveThenSettle89 o :=
  all_destinations (named_start C hc b) o

end ServedStudy
