/-
name: APFSib_Write_on_a_second_member_which_branch_was_run_and_bring_the_branches_together_and_on_the_prepared_pair_every_share_is_what_it_is_for_the_branches_kept_apart
title: Write on a second member which branch was run and bring the branches together and on the prepared pair every share is what it is for the branches kept apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 With each branch goes a turn of a second member of one context, the tag, and no two of these leave the tag alike. The shares are those of the branches kept apart, with no record needed for that, and the marks that stand on the pair at the close say which branch was run. The same is so of families kept apart.
 Proved here: own_is_size, number_nil, number_cons, number_app, number_flat, number_still, unit_ph, size_of_a_reading, Tags.dot, sizes_add, atTag_is, atIt_is, beside_reads, go_tag, go_it, go_both, number_beside, all_beside, number_with_tag, after_flat, number_together, own_together, own_still, one_branch_returns_it, number_at_it, after_families, own_of_one_family, atIt_nothing, one_family_returns_it, one_family_and_one_branch, marked_tells, alike_only_if_one, ph_ne, the_marks_say_which.
note: Sib 703 and its follow-up, passed by Auditor 340, 341 and 350. The limits are hers. The list of branches, the tag and its turns are supplied. What is equal is the shares, and not the histories or their cost, and no one device is claimed for every menu. The plain merge is right on the prepared pair and can return twice the whole elsewhere, so a question on every state takes the tag at right angles and the sweep, with a reference m times as large, and a complete measurement takes the outcome left over. The record says which branch for a fixed menu, read at the slot set beforehand. The tag is kept only where the pair has no steps but the two members' own: the full drawing has a way round it. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_BranchesEachWithItsTurnOfASecondMemberCalledTheTagAndAllOfThemBroughtTogetherAsOne
import Theorems.Thm_APFSib_No_share_that_can_still_be_asked_for_sees_how_a_recorded_ring_stood_to_the_others_and_parting_a_family_by_how_an_output_reads_is_no_step_on_states
import Theorems.Thm_APFSib_Two_states_that_one_share_tells_apart_on_a_blank_page_are_told_apart_by_no_share_once_the_ring_they_share_is_recorded
import Definitions.Def_APFSib_AFamilyPartedByHowOneOutputReads
import Definitions.Def_APFSib_TwoStatesWhoseRingsAllStandOneWayOrAsOftenAsNotOppositeToTheRingRecorded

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

variable {m n c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)}

theorem own_is_size (eps : ℝ) (T : Tests' F) (S : List (Own F)) (P : List (Seen F)) : own eps T S P = eps * size (number (after S P)) := by
  rw [own, score_eq, size]
  conv_rhs => rw [number_after]
  rw [number_after]; rfl

theorem number_nil : number ([] : List (Seen F)) = 0 := by simp [number, famNum]

theorem number_cons (x : Seen F) (P : List (Seen F)) : number (x :: P) = phases x.reads + number P := by simp [number, famNum]

theorem number_app (P Q : List (Seen F)) : number (P ++ Q) = number P + number Q := by
  induction P with
  | nil => rw [List.nil_append, number_nil, zero_add]
  | cons x P ih => rw [List.cons_append, number_cons, number_cons, ih, add_assoc]

theorem number_flat {α : Type*} (l : List α) (f : α → List (Seen F)) : number (l.flatMap f) = (l.map fun a => number (f a)).sum := by
  induction l with
  | nil => simp [number_nil]
  | cons a l ih => rw [List.flatMap_cons, number_app, ih, List.map_cons, List.sum_cons]

theorem number_still (L : ℕ) (P : List (Seen F)) : number (after (List.replicate L nothing) P) = (L : ℂ) • number P := by
  induction L with
  | zero => simp [after, number_nil]
  | succ L ih =>
    have e : after (List.replicate (L + 1) (nothing : Own F)) P = P ++ after (List.replicate L nothing) P := by
      rw [List.replicate_succ, after, List.flatMap_cons]; congr 1
      exact (List.map_congr_left fun x _ => rfl).trans (List.map_id P)
    rw [e, number_app, ih, Nat.cast_succ, add_smul, one_smul, add_comm]

/-- every reading has size `n`: each ring's number is a unit -/
theorem unit_ph (b d : Bool) : star (ph b d) * ph b d = 1 := by cases b <;> cases d <;> simp [ph]

theorem size_of_a_reading (o : Outs m) : star (phases o) ⬝ᵥ phases o = (m : ℂ) := by
  rw [dotProduct]
  simp only [Pi.star_apply, phases, unit_ph, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem Tags.dot (t : Tags A c) (j j' : Fin c) : star (phases (t.at j).reads) ⬝ᵥ phases (t.at j').reads = if j = j' then (m : ℂ) else 0 := by
  by_cases h : j = j'
  · subst h; rw [if_pos rfl, size_of_a_reading]
  · rw [if_neg h]; exact t.apart j j' h

/-- numbers put side by side with tags: the sizes add, and nothing is left between them -/
theorem sizes_add (t : Tags A c) (w : Fin c → Fin n → ℂ) (v : Fin (m * n) → ℂ) (h : ∀ i r, v (ringAt (i, r)) = ∑ j, phases (t.at j).reads i * w j r) : size v = m * ∑ j, size (w j) := by
  have e : star v ⬝ᵥ v = (m : ℂ) * ∑ j, (star (w j) ⬝ᵥ w j) := by
    have a : star v ⬝ᵥ v = ∑ r, ∑ i, star (v (ringAt (i, r))) * v (ringAt (i, r)) := by
      rw [dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type, Finset.sum_comm]; rfl
    have b : ∀ r, ∑ i, star (v (ringAt (i, r))) * v (ringAt (i, r)) = (m : ℂ) * ∑ j, star (w j r) * w j r := fun r => by
      have x : ∀ i, star (v (ringAt (i, r))) * v (ringAt (i, r)) = ∑ j, ∑ j', (star (w j r) * w j' r) * (star (phases (t.at j).reads i) * phases (t.at j').reads i) := fun i => by
        rw [h, star_sum, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by rw [star_mul']; ring
      simp only [x]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have y : ∀ j', ∑ i, (star (w j r) * w j' r) * (star (phases (t.at j).reads i) * phases (t.at j').reads i) = (star (w j r) * w j' r) * if j = j' then (m : ℂ) else 0 := fun j' => by
        rw [← Finset.mul_sum, ← t.dot j j']; rfl
      simp only [y]; simp; ring
    rw [a]; simp only [b]; rw [← Finset.mul_sum, Finset.sum_comm]; rfl
  rw [size, e]
  simp only [size]
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]

variable (b : Both A F C) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1)

theorem atTag_is (u : Own A) : AtFirst (n := n) u (atTag b u) := (b.first u).choose_spec

theorem atIt_is (v : Own F) : AtSecond (m := m) v (atIt b v) := (b.second v).choose_spec

theorem beside_reads (a : Seen A) (x : Seen F) : (beside b hA a x).reads = across a.reads x.reads := (C.every (across a.reads x.reads)).choose_spec

theorem go_tag (u : Own A) (a : Seen A) (x : Seen F) (z : Seen C) (h : z.reads = across a.reads x.reads) : (Seen.go (atTag b u) z).reads = across (Seen.go u a).reads x.reads := atTag_is b u a.1 x.reads z.1 h

theorem go_it (v : Own F) (a : Seen A) (x : Seen F) (z : Seen C) (h : z.reads = across a.reads x.reads) : (Seen.go (atIt b v) z).reads = across a.reads (Seen.go v x).reads := atIt_is b v a.reads x.1 z.1 h

theorem go_both (u : Own A) (v : Own F) (a : Seen A) (x : Seen F) (z : Seen C) (h : z.reads = across a.reads x.reads) :
    (Seen.go (Own.andThen (atTag b u) (atIt b v)) z).reads = across (Seen.go u a).reads (Seen.go v x).reads := by
  have : (Seen.go (Own.andThen (atTag b u) (atIt b v)) z).reads = (Seen.go (atIt b v) (Seen.go (atTag b u) z)).reads := by
    show C.reads (C.run ((atTag b u).steps ++ (atIt b v).steps) z.1) = _
    rw [run_app]; rfl
  rw [this]; exact go_it b v _ x _ (go_tag b u a x z h)

/-- a family of pairs has the product for its number -/
theorem number_beside (a : Seen A) (Q : List (Seen C)) (P : List (Seen F)) (h : List.Forall₂ (fun z x => z.reads = across a.reads x.reads) Q P) (i : Fin m) (r : Fin n) :
    number Q (ringAt (i, r)) = phases a.reads i * number P r := by
  induction h with
  | nil => simp [number_nil]
  | cons e _ ih => rw [number_cons, number_cons, Pi.add_apply, Pi.add_apply, ih, e, a_pair_reads_the_product, mul_add]

theorem all_beside (a : Seen A) (P : List (Seen F)) : List.Forall₂ (fun z x => z.reads = across a.reads x.reads) (P.map (beside b hA a)) P := by
  induction P with
  | nil => exact .nil
  | cons x P ih => exact .cons (beside_reads b hA a x) ih

theorem number_with_tag (u : Own A) (S : List (Own F)) (a : Seen A) (P : List (Seen F)) (i : Fin m) (r : Fin n) :
    number (after (withTag b u S) (P.map (beside b hA a))) (ringAt (i, r)) = phases (Seen.go u a).reads i * number (after S P) r := by
  induction S with
  | nil => simp [withTag, after, number_nil]
  | cons v S ih =>
    have e : after (withTag b u (v :: S)) (P.map (beside b hA a)) = (P.map (beside b hA a)).map (Seen.go (Own.andThen (atTag b u) (atIt b v))) ++ after (withTag b u S) (P.map (beside b hA a)) := by
      simp [withTag, after]
    have e' : after (v :: S) P = P.map (Seen.go v) ++ after S P := by simp [after]
    rw [e, e', number_app, number_app, Pi.add_apply, Pi.add_apply, ih, mul_add]
    congr 1
    refine number_beside _ _ _ ?_ i r
    clear ih e e'
    induction P with
    | nil => exact .nil
    | cons x P ih => exact .cons (go_both b u v a x _ (beside_reads b hA a x)) ih

theorem after_flat {α : Type*} (l : List α) (f : α → List (Own C)) (Q : List (Seen C)) : after (l.flatMap f) Q = l.flatMap fun a => after (f a) Q := by simp [after, List.flatMap_assoc]

theorem number_together (t : Tags A c) (S : Fin c → List (Own F)) (P : List (Seen F)) (i : Fin m) (r : Fin n) :
    number (after (together b t S) (P.map (beside b hA t.start))) (ringAt (i, r)) = ∑ j, phases (t.at j).reads i * number (after (S j) P) r := by
  have e : ∀ l : List (Fin c), number (l.flatMap fun j => after (withTag b (t.turn j) (S j)) (P.map (beside b hA t.start))) (ringAt (i, r)) =
      (l.map fun j => phases (t.at j).reads i * number (after (S j) P) r).sum := fun l => by
    induction l with
    | nil => simp [number_nil]
    | cons j l ih => rw [List.flatMap_cons, number_app, Pi.add_apply, ih, number_with_tag, List.map_cons, List.sum_cons]; rfl
  rw [together, after_flat, e, ← List.ofFn_eq_map, List.sum_ofFn]

/-- **The branches brought together, each with its tag, are billed as the branches kept apart are,** as many times over as the tag has rings -/
theorem own_together (eps : ℝ) (t : Tags A c) (S : Fin c → List (Own F)) (P : List (Seen F)) (T : Tests' F) (T' : Tests' C) :
    own eps T' (together b t S) (P.map (beside b hA t.start)) = m * ∑ j, own eps T (S j) P := by
  rw [own_is_size, sizes_add t (fun j => number (after (S j) P)) _ fun i r => number_together b hA t S P i r]
  simp only [own_is_size]
  rw [← Finset.mul_sum]; ring

theorem own_still (eps : ℝ) (a : Seen A) (L : ℕ) (P : List (Seen F)) (T : Tests' F) (T' : Tests' C) :
    own eps T' (List.replicate L nothing) (P.map (beside b hA a)) = m * own eps T (List.replicate L nothing) P := by
  let t : Tags A 1 := ⟨a, fun _ => nothing, fun j j' h => absurd (Subsingleton.elim j j') h⟩
  have h : ∀ i r, number (after (List.replicate L (nothing : Own C)) (P.map (beside b hA a))) (ringAt (i, r)) = ∑ j : Fin 1, phases (t.at j).reads i * number (after (List.replicate L nothing) P) r := fun i r => by
    rw [number_still, number_still, Pi.smul_apply, Pi.smul_apply, number_beside a _ P (all_beside b hA a P), Fin.sum_univ_one]
    show _ = phases a.reads i * _
    simp only [smul_eq_mul]; ring
  rw [own_is_size, own_is_size, sizes_add t (fun _ => number (after (List.replicate L nothing) P)) _ h, Fin.sum_univ_one]; ring

/-- **1. One branch, with a tag, returns what the branches kept apart return.** Every share, on every state, and with nothing recorded -/
theorem one_branch_returns_it (hm : 0 < m) (t : Tags A c) (S : Fin c → List (Own F)) (G : List (List (Seen F))) (eps : ℝ) (T : Tests' F) (T' : Tests' C) (N L : ℕ) :
    shareOf eps T' N L [together b t S] (G.map (List.map (beside b hA t.start))) = shareOf eps T N L (List.ofFn S) G := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have top : ∀ G : List (List (Seen F)), ((G.map (List.map (beside b hA t.start))).map fun P => own eps T' (together b t S) P).sum = m * ((List.ofFn S).map fun S => (G.map fun P => own eps T S P).sum).sum := fun G => by
    rw [List.map_ofFn, List.sum_ofFn]
    induction G with
    | nil => simp
    | cons P G ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, own_together b hA eps t S P T T', ← mul_add, ← Finset.sum_add_distrib]
      simp
  have ref : ((G.map (List.map (beside b hA t.start))).map fun P => own eps T' (List.replicate L nothing) P).sum = m * (G.map fun P => own eps T (List.replicate L nothing) P).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun P _ => own_still b hA eps t.start L P T T'
  rw [shareOf, shareOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, top, ref, ← mul_assoc, mul_comm (N : ℝ) (m : ℝ), mul_assoc, mul_div_mul_left _ _ m0]

theorem number_at_it (S : List (Own F)) (a : Seen A) (P : List (Seen F)) (i : Fin m) (r : Fin n) :
    number (after (S.map (atIt b)) (P.map (beside b hA a))) (ringAt (i, r)) = phases a.reads i * number (after S P) r := by
  induction S with
  | nil => simp [after, number_nil]
  | cons v S ih =>
    have e : after ((v :: S).map (atIt b)) (P.map (beside b hA a)) = (P.map (beside b hA a)).map (Seen.go (atIt b v)) ++ after (S.map (atIt b)) (P.map (beside b hA a)) := by simp [after]
    have e' : after (v :: S) P = P.map (Seen.go v) ++ after S P := by simp [after]
    rw [e, e', number_app, number_app, Pi.add_apply, Pi.add_apply, ih, mul_add]
    congr 1
    refine number_beside a _ _ ?_ i r
    clear ih e e'
    induction P with
    | nil => exact .nil
    | cons x P ih => exact .cons (go_it b v a x _ (beside_reads b hA a x)) ih

theorem after_families (S : List (Own C)) {α : Type*} (l : List α) (Q : α → List (Seen C)) : number (after S (l.flatMap Q)) = (l.map fun a => number (after S (Q a))).sum := by
  rw [number_after, number_flat]
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, mulVec_add, ih, List.map_cons, List.sum_cons, number_after]

theorem own_of_one_family (eps : ℝ) (t : Tags A c) (S : List (Own F)) (P : Fin c → List (Seen F)) (T : Tests' F) (T' : Tests' C) :
    own eps T' (S.map (atIt b)) (oneFamily b hA t P) = m * ∑ k, own eps T S (P k) := by
  have h : ∀ i r, number (after (S.map (atIt b)) (oneFamily b hA t P)) (ringAt (i, r)) = ∑ k, phases (t.at k).reads i * number (after S (P k)) r := fun i r => by
    rw [oneFamily, after_families, ← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => number_at_it b hA S _ _ i r
  rw [own_is_size, sizes_add t _ _ h]
  simp only [own_is_size]
  rw [← Finset.mul_sum]; ring

theorem atIt_nothing (L : ℕ) (eps : ℝ) (T' : Tests' C) (Q : List (Seen C)) (t : Tags A c) (P : Fin c → List (Seen F)) (h : Q = oneFamily b hA t P) :
    own eps T' (List.replicate L nothing) Q = own eps T' ((List.replicate L (nothing : Own F)).map (atIt b)) Q := by
  subst h
  have x : number (after (List.replicate L (nothing : Own C)) (oneFamily b hA t P)) = number (after ((List.replicate L (nothing : Own F)).map (atIt b)) (oneFamily b hA t P)) := by
    funext p
    obtain ⟨⟨i, r⟩, rfl⟩ := ringAt.surjective p
    rw [number_still, Pi.smul_apply, oneFamily, after_families, number_flat, ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn, List.sum_ofFn, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [number_at_it, number_still, number_beside _ _ (P k) (all_beside b hA _ _)]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [own_is_size, own_is_size, x]

/-- **2. One family, with a tag, returns what the families kept apart return** -/
theorem one_family_returns_it (hm : 0 < m) (t : Tags A c) (E : List (List (Own F))) (P : Fin c → List (Seen F)) (eps : ℝ) (T : Tests' F) (T' : Tests' C) (N L : ℕ) :
    shareOf eps T' N L (E.map (List.map (atIt b))) [oneFamily b hA t P] = shareOf eps T N L E (List.ofFn P) := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have one : ∀ S : List (Own F), ([oneFamily b hA t P].map fun Q => own eps T' (S.map (atIt b)) Q).sum = m * ((List.ofFn P).map fun P => own eps T S P).sum := fun S => by
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, own_of_one_family b hA eps t S P T T', List.map_ofFn, List.sum_ofFn]; rfl
  have top : ((E.map (List.map (atIt b))).map fun S => ([oneFamily b hA t P].map fun Q => own eps T' S Q).sum).sum = m * (E.map fun S => ((List.ofFn P).map fun P => own eps T S P).sum).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun S _ => one S
  have ref : ([oneFamily b hA t P].map fun Q => own eps T' (List.replicate L nothing) Q).sum = m * ((List.ofFn P).map fun P => own eps T (List.replicate L nothing) P).sum := by
    rw [← one, List.map_cons, List.map_nil, List.map_cons, List.map_nil, atIt_nothing b hA L eps T' _ t P rfl]
  rw [shareOf, shareOf, top, ref, ← mul_assoc, mul_comm (N : ℝ) (m : ℝ), mul_assoc, mul_div_mul_left _ _ m0]

include b hA in
/-- **So every share is a share of one family and one branch,** on a larger context: one tag for the branches and one for the families -/
theorem one_family_and_one_branch {m' c' : ℕ} {A' : Context m'} {C' : Context (m' * (m * n))} (b' : Both A' C C') (hA' : ∃ w ∈ holdsIn A', ract w = Complex.I • 1) (hm : 0 < m) (hm' : 0 < m')
    (t : Tags A c) (t' : Tags A' c') (S : Fin c → List (Own F)) (P : Fin c' → List (Seen F)) :
    ∃ (Z : List (Own C')) (Q : List (Seen C')), ∀ (eps : ℝ) (T : Tests' F) (T'' : Tests' C') (N L : ℕ), shareOf eps T'' N L [Z] [Q] = shareOf eps T N L (List.ofFn S) (List.ofFn P) := by
  refine ⟨(together b t S).map (atIt b'), oneFamily b' hA' t' fun k => (P k).map (beside b hA t.start), fun eps T T'' N L => ?_⟩
  obtain ⟨T'⟩ := it_has_tests (F := C)
  rw [← one_branch_returns_it b hA hm t S (List.ofFn P) eps T T' N L, List.map_ofFn]
  exact one_family_returns_it b' hA' hm' t' [together b t S] _ eps T' T'' N L

theorem marked_tells {x y : F.X} (h : marked x = marked y) : F.reads x = F.reads y := by
  funext i
  have := Finset.ext_iff.1 h i
  simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact Bool.eq_iff_iff.2 this

theorem alike_only_if_one (hm : 0 < m) (t : Tags A c) {j j' : Fin c} {u v : ℂ} (hv : v ≠ 0) (h : ∀ i, phases (t.at j).reads i * u = phases (t.at j').reads i * v) : j = j' := by
  by_contra ne
  have d := t.dot j j'
  have d' := t.dot j' j'
  rw [if_neg ne] at d
  rw [if_pos rfl] at d'
  have : star u * (star (phases (t.at j).reads) ⬝ᵥ phases (t.at j').reads) = star v * (star (phases (t.at j').reads) ⬝ᵥ phases (t.at j').reads) := by
    simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg star (h i)
    simp only [star_mul'] at this
    rw [← mul_assoc, ← mul_assoc, mul_comm (star u), this, mul_comm (star v)]
  rw [d, d', mul_zero] at this
  exact mul_ne_zero (star_ne_zero.2 hv) (by exact_mod_cast hm.ne') this.symm

theorem ph_ne (b d : Bool) : ph b d ≠ 0 := by cases b <;> cases d <;> simp [ph]

/-- **3. The marks that stand on the pair say which branch was run,** whatever the member was and whatever run of the branch it had -/
theorem the_marks_say_which (hm : 0 < m) (hn : 0 < n) (t : Tags A c) {j j' : Fin c} {x y : Seen F} (h : marked (beside b hA (t.at j) x).1 = marked (beside b hA (t.at j') y).1) : j = j' := by
  have e : (beside b hA (t.at j) x).reads = (beside b hA (t.at j') y).reads := marked_tells h
  rw [beside_reads, beside_reads] at e
  refine alike_only_if_one hm t (u := phases x.reads ⟨0, hn⟩) (v := phases y.reads ⟨0, hn⟩) (ph_ne _ _) fun i => ?_
  rw [← a_pair_reads_the_product, ← a_pair_reads_the_product, e]

end APFSib.ItsOwnStates.BranchTag
