/-
name: APFVoid_each_open_pair_of_labels_is_latched_and_read_back_twice_inside_the_original_whole_bill_and_every_weighting_of_the_open_pairs_scores_two
title: Each open pair of labels is latched and read back twice inside the original whole bill, and every weighting of the open pairs scores two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, Closet 4bef26e9a, void/raw-crossed-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 From any paid state of the original receiver.
 1. beforeOffer: the source, the meeting and the panel are paid for.
 2. branches: the word that reads one flag, latches its two labels, one on each bank, and reads both back is allowed exactly when that flag is lit.
    When it is allowed, the bill is three epsilon and each label is the one offered.
 3. namedStart: the same from either original launch, with one settled state for every later choice.
 4. bothLive: both lit flags can be read one after the other before anything is latched.
 5. crossedScore: put any weights that sum to one on the allowed pairs in each assignment. The two signed sums add up to two.
note: Void: these are offers of joint outcomes on two banks of one receiver. Two separate instruments on two receivers held together, and a draw that selects one outcome, are not supplied. The named start rests on the original paired field (pairOf), so it does not derive the shared turn. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWordOfTheTrialTheTwoLabelsPutOnTheTwoBanksAndTheSignedSumOfFourWeights
import Theorems.Thm_APFVoid_on_the_sixteen_entry_bank_of_one_receiver_the_offers_after_the_chosen_meeting_are_the_opposite_pairs_in_both_assignments_of_the_two_tests
import Definitions.Def_APFVoid_TheSixteenEntryBankTheChosenMeetingThePanelOfFourFlagsAndTheTableOfLitFlags

set_option autoImplicit false

namespace Astra.RawCrossed316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Lead Local see slot runAt wireAt applyWire weaken attach)

open Seeker.Cells151 (readCell)

open Seeker.Reuse116 (remaining)

open APFOne.OccupiedFlight (charge)

open Seeker.Price086 (bill86)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

private theorem flagValue (z : Room) (a b : Bool) :
    value (z.2.2 (flagPin a b)) = shown z a b := by cases a <;> cases b <;> rfl

private theorem queryRuns (n : Fin 18) (z t : Room) :
    Executes step (query n) z t ↔ value (z.2.2 n) = true ∧ t = z :=
  Seeker.Cells151.readIff (.inr n) z t

private theorem queryPaid {v : Local} {z : Room} (p : Seeker.Persistence307.paid C hr x v z)
    (own : drawn z) (n : Fin 18) (h : value (z.2.2 n) = true) :
    Seeker.Persistence307.paid C hr x (v.append (query n)) z :=
  attach p _ z.2 ((queryRuns n z z).mpr ⟨h,rfl⟩) own (Seeker.Cells151.cost (.inr n))

theorem keepBoth (z : Room) (right a b member answer : Bool) (live : shown z a b = true) :
    value ((latched z right a b).2.2 (pin member answer)) = true ↔
      answer = (if member = right then a else b) := by
  cases right <;> cases a <;> cases b <;> cases member <;> cases answer <;>
    first | exact ⟨fun _ => rfl,fun _ => live⟩ | exact Iff.rfl |
      (change (false = true ↔ true = false); decide)

theorem beforeOffer (p : paid C hr x w s) (k on right : Bool) :
    Seeker.Persistence307.paid C hr x (startWord w k on) (prepared s k on) ∧
    Seeker.Persistence307.paid C hr x (screenWord w k on right) (screened s k on right) := by
  have pre := applyWire (weaken p) (sourceWire k) (fun _ => rfl)
  have meet := applyWire pre (interaction on) (fun _ => rfl)
  exact ⟨meet,applyWire meet (panel right) (fun _ => rfl)⟩

/-- Exact positive branch admission; both pointer reads are in the history.
    Success returns the same latched room after either read. -/
theorem branches (p : paid C hr x w s) (k on right a b : Bool) :
    let z := screened s k on right
    let v := screenWord w k on right
    let u := afterOffers v right a b
    let f := latched z right a b
    (InClass C gTwo x ⟨gTwo,u⟩ ↔ lamp k on right a b (signAt s 0) (signAt s 1) = true) ∧
    (InClass C gTwo x ⟨gTwo,u⟩ →
      Seeker.Persistence307.paid C hr x u f ∧ (∀ ε, bill86 ε u = 3 * ε) ∧
      ∀ member answer, value (f.2.2 (pin member answer)) = true ↔
        answer = (if member = right then a else b)) := by
  intro z v u f
  have panelPaid := (beforeOffer p k on right).2
  have table : shown z a b = lamp k on right a b (signAt s 0) (signAt s 1) :=
    report s p.2.2.1.2.2 k on right a b
  have forward (go : InClass C gTwo x ⟨gTwo,u⟩) : shown z a b = true := by
    obtain ⟨⟨t,e⟩,_⟩ := go
    obtain ⟨_,h,_⟩ := (executes_append step _ _ _ _).mp e
    obtain ⟨_,h,_⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨_,h,_⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨start,base,hit⟩ := (executes_append step _ _ _ _).mp h
    have eq := Seeker.Prediction312.uniqueEnd v base panelPaid.1
    subst start
    exact (flagValue z a b).symm.trans ((queryRuns _ _ _).mp hit).1
  have back (live : shown z a b = true) : Seeker.Persistence307.paid C hr x u f := by
    have first := queryPaid panelPaid (fun _ => rfl) (flagPin a b) ((flagValue z a b).trans live)
    have recorded := applyWire first (markPair right a b) (fun _ => rfl)
    have left := (keepBoth z right a b false (if right then b else a) live).mpr (by cases right <;> rfl)
    have second := (keepBoth z right a b true (if right then a else b) live).mpr (by cases right <;> rfl)
    have one := queryPaid recorded (fun _ => rfl) _ left
    exact queryPaid one (fun _ => rfl) _ second
  refine ⟨⟨fun g => table.symm.trans (forward g),fun h => (back (table.trans h)).2.1⟩,?_⟩
  intro g
  have h := forward g
  have paidEnd := back h
  exact ⟨paidEnd,paidEnd.2.2.2.2.1,fun member answer => keepBoth z right a b member answer h⟩

/-- The supplied original B06 launch gives a single settled cut for every
    preparation and both subsequent allocations of the tests. -/
theorem namedStart (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site side Seeker.Pair083.named83
    let w := Seeker.Domain089.serveThenSettle89
    let s := Seeker.Domain089.afterService89 Seeker.Pair083.named83
    paid C hr x w s ∧ ∀ k on right a b,
      InClass C gTwo x ⟨gTwo,afterOffers (screenWord w k on right) right a b⟩ ↔
        lamp k on right a b (signAt s 0) (signAt s 1) = true := by
  intro x w s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p,_⟩ := Seeker.Meet317.named C hc hr side
  exact ⟨p,fun k on right a b => (branches p k on right a b).1⟩

/-- Both positive support flags can be inspected on one unlatched panel.
    The two offered completions therefore need a separate selection law
    before they describe one sampled outcome per preparation. -/
theorem bothLive (p : paid C hr x w s) (right : Bool) :
    let z := screened s false true right
    let v := screenWord w false true right
    Seeker.Persistence307.paid C hr x ((v.append (query (flagPin false true))).append
      (query (flagPin true false))) z := by
  intro z v
  have live (a b : Bool) (h : a ≠ b) : shown z a b = true := by
    rw [report s p.2.2.1.2.2, (menu _ _ right a b).1, decide_eq_true h]
  have first := queryPaid (beforeOffer p false true right).2 (fun _ => rfl) (flagPin false true)
    (live false true (by decide))
  exact queryPaid first (fun _ => rfl) (flagPin true false) (live true false (by decide))

/-- The score does not require probabilities for choosing between the two
    live offers. It is identical for every normalized weighting of the
    actually admitted completions in each assignment. -/
theorem crossedScore (p : paid C hr x w s) (weights : Bool → Bool → Bool → ℝ)
    (total : ∀ r, weights r false false + weights r false true +
      weights r true false + weights r true true = 1)
    (support : ∀ r a b, ¬InClass C gTwo x
      ⟨gTwo,afterOffers (screenWord w false true r) r a b⟩ → weights r a b = 0) :
    signed (weights false) + signed (weights true) = 2 := by
  have dark (r a : Bool) : weights r a a = 0 := by
    apply support r a a
    rw [(branches p false true r a a).1,(menu _ _ r a a).1]
    simp
  have one (r : Bool) : signed (weights r) = 1 := by
    have h := total r
    rw [dark r false,dark r true] at h
    unfold signed
    rw [dark r false,dark r true]
    linarith
  rw [one,one]
  norm_num

end Astra.RawCrossed316
