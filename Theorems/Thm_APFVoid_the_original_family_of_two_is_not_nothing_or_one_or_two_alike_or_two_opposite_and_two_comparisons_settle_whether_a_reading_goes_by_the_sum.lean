/-
name: APFVoid_the_original_family_of_two_is_not_nothing_or_one_or_two_alike_or_two_opposite_and_two_comparisons_settle_whether_a_reading_goes_by_the_sum
title: The original family of two is not nothing, or one, or two alike, or two opposite, and two comparisons settle whether a reading goes by the sum
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. actualSize, memberComparison, fourOffersOutside: on 097 the two members differ by a quarter on one ring, so the four simplest families of the multiplicity rule do not occur there.
 2. sameEntriesOnEachRing: two preparations have the same entries on each ring apart, paired another way.
 3. twoComparisons, paidPanels: a reading that keeps what 097 keeps goes by the exact sum over the whole menu exactly when it agrees on two given pairs.
 4. originalAndSign: the original packing passes both, and the packing by signs fails both, on both launches.
note: So the multiplicity rule is not tested on 097 by its simplest cases. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_a_common_half_turn_and_one_axis_comparison_are_exactly_what_is_needed_for_all_paid_futures
import Theorems.Thm_APFSeeker_equal_oriented_multiplicities_and_disjoint_companions_allow_different_paid_futures

set_option autoImplicit false

namespace Astra.FourOffers097

open APFOccupant.AnyRings APFOccupant.Sum508

open Seeker.Groups097 (entry97 family97 members97)

open Seeker.RingTest (D rev)

open Seeker.Persistence308 (a b c d companions companionChoice literalIff)

open Seeker.Original097 (joint97)

open Seeker.Groups097 (group97 sum97)

open Seeker.Note156 (numbers)

open Seeker.HeldEnd097 (History sourceFamily97 heldMembers97)

theorem actualSize (p : History) : (sourceFamily97 p).length = 2 :=
  (heldMembers97 p).1

/-- On the second ring the second member is a quarter turn away.
    The first ring never gives two identical signed entries either. -/
theorem memberComparison : ∀ x y : D,
    entry97 x y true 1 ≠ entry97 x y false 1 ∧
    entry97 x y true 1 ≠ -(entry97 x y false 1) ∧
    entry97 x y true 0 ≠ entry97 x y false 0 := by decide +kernel

/-- Each proposed whole family is outside the image, even at the level
    of its list of individual member readings. -/
theorem fourOffersOutside (x y : D) (w : Vec 2) :
    numbers (family97 x y) ≠ [] ∧ numbers (family97 x y) ≠ [w] ∧
    numbers (family97 x y) ≠ [w, w] ∧ numbers (family97 x y) ≠ [w, -w] := by
  rw [members97]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro h
    obtain ⟨first, tail⟩ := List.cons.inj h
    have second := (List.cons.inj tail).1
    exact (memberComparison x y).1 (congrFun (second.trans first.symm) 1)
  · intro h
    obtain ⟨first, tail⟩ := List.cons.inj h
    have second := (List.cons.inj tail).1
    subst w
    exact (memberComparison x y).2.1 (congrFun second 1)

/-- The BA and DA preparations used by the paid cell-13 test already agree
    on the signed entries up to order on each ring separately.
    The first ring has a genuine opposite pair. Its pairing to ring two changes. -/
theorem sameEntriesOnEachRing :
    entry97 b a false 0 = entry97 d a true 0 ∧
    entry97 b a true 0 = entry97 d a false 0 ∧
    entry97 b a false 1 = entry97 d a false 1 ∧
    entry97 b a true 1 = entry97 d a true 1 ∧
    entry97 b a true 0 = -(entry97 b a false 0) := by decide +kernel

/-- Two comparisons decide respect for exact signed sums on the entire
    097 menu, given the original recovery and disjoint-companion tests. -/
theorem twoComparisons {α : Type} (F : D → D → α)
    (recover : ∀ x y u v, F x y = F u v → joint97 x y = joint97 u v)
    (loss : companions F) :
    (∀ x y u v, sum97 x y = sum97 u v → F x y = F u v) ↔
    F b a = F d a ∧ F b b = F d b := by
  rw [literalIff]
  constructor
  · intro all
    exact ⟨all b a, all b b⟩
  rintro ⟨ba, bb⟩
  have neighbor (x y : D) : F x y = F (rev x) y ∨
      (group97 x = false ∧ F x y = F x (rev y)) := by
    obtain ⟨u, v, eq, disjoint⟩ := loss x y
    rcases companionChoice x y u v (recover _ _ _ _ eq) disjoint with
      ⟨rfl, rfl⟩ | ⟨g, rfl, rfl⟩
    · exact Or.inl eq
    · exact Or.inr ⟨g, eq⟩
  have undo : ∀ t : D, rev (rev t) = t := by decide +kernel
  have otherSide (x y : D) (top : F x y = F (rev x) y) :
      F x (rev y) = F (rev x) (rev y) := by
    rcases neighbor x (rev y) with bottom | ⟨_, left⟩
    · exact bottom
    rcases neighbor (rev x) (rev y) with bottom | ⟨_, right⟩
    · simpa only [undo] using bottom.symm
    · rw [undo] at left right
      exact left.trans (top.trans right.symm)
  have row (y : D) : F b y = F d y := by
    obtain ⟨p, q⟩ := y
    cases p <;> cases q
    · exact ba
    · exact otherSide b b bb
    · exact bb
    · exact otherSide b a ba
  intro x y
  rcases neighbor x y with direct | ⟨cancelled, _⟩
  · exact direct
  · have phases : ∀ t : D, group97 t = false → t = b ∨ t = d := by decide +kernel
    rcases phases x cancelled with rfl | rfl
    · exact row y
    · exact (row y).symm

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation LawsOfForm

open APFOriented Seeker.Persistence308

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Derivation (flatFinish)

open Seeker.Service097 (LocalWord)

open Seeker.Kin097 (testedAt97)

open Seeker.Return (satisfies)

open Seeker.Families090 (cellTest90)

private theorem equalBits : ∀ p q : Bool, (p = true ↔ q = true) → p = q := by decide

/-- Compare the original paid cell queries from one common start with
    their whole prefixes. Each cell is a separate possible continuation. -/
theorem paidPanels (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : Room) (w : D → D → LocalWord) (m : D → D → Memory)
    (served : ∀ x y, Executes step (w x y) s (flatFinish (m x y)) ∧
      satisfies C hr (flatFinish (m x y)) ∧ charge (w x y) = keys)
    (recover : ∀ x y u v, paidFuture C s (w x y) = paidFuture C s (w u v) →
      joint97 x y = joint97 u v)
    (loss : companions (fun x y => paidFuture C s (w x y))) :
    let F := fun x y => paidFuture C s (w x y)
    let sameTests := fun y => ∀ j : Fin 18,
      F b y gTwo (cellTest90 j) ↔ F d y gTwo (cellTest90 j)
    (∀ x y u v, omult oppN (tallyN (testedAt97 x y)) =
      omult oppN (tallyN (testedAt97 u v)) → F x y = F u v) ↔
      sameTests a ∧ sameTests b := by
  intro F sameTests
  have totals (x y u v : D) : omult oppN (tallyN (testedAt97 x y)) =
      omult oppN (tallyN (testedAt97 u v)) ↔ sum97 x y = sum97 u v := by
    rw [← one_number_exactly_when_one_oriented_multiplicity,
      (inputFamily false x y).2.2.2.2, (inputFamily false u v).2.2.2.2]
  simp_rw [totals]
  rw [twoComparisons F recover loss]
  have panel (y : D) : F b y = F d y ↔ sameTests y := by
    constructor
    · intro eq j
      rw [eq]
    · intro tests
      obtain ⟨eb, sb, kb⟩ := served b y
      obtain ⟨ed, sd, kd⟩ := served d y
      apply (allFutures C hc hr eb ed kb kd sb sd).mpr
      intro j
      have t := tests j
      change InClass C gTwo s ⟨gTwo, (w b y).append (cellTest90 j)⟩ ↔
        InClass C gTwo s ⟨gTwo, (w d y).append (cellTest90 j)⟩ at t
      have left := (Seeker.Service097.checked97 C hc hr _ _ _ j eb kb sb).2.2.1
      have right := (Seeker.Service097.checked97 C hc hr _ _ _ j ed kd sd).2.2.1
      exact equalBits _ _ (left.symm.trans (t.trans right))
  exact and_congr (panel a) (panel b)

/-- The original packing passes both comparisons on every paid continuation.
    The symmetric sign packing splits both at the same old cell. -/
theorem originalAndSign (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) :
    let s := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site e m
    let baseline := fun x y => paidFuture C s (Seeker.Chain097.history97 x y)
    let signal := fun x y => paidFuture C s (relationHistory x y) gTwo (cellTest90 13)
    (∀ y, baseline b y = baseline d y) ∧
      signal b a ∧ ¬signal d a ∧ ¬signal b b ∧ signal d b := by
  intro s baseline signal
  constructor
  · intro y
    exact (originalProfile C hc hr e m b y d y).mpr ((Seeker.Groups097.phaseClass97 ..).mpr
      ⟨rfl, Or.inr rfl⟩)
  · have test (x y : D) : signal x y ↔ value ((relationMemory x y).2 13) = true :=
      (signTest C hc hr e m x y 13).2.2.1
    exact ⟨(test b a).mpr rfl, fun h => Bool.false_ne_true ((test d a).mp h),
      fun h => Bool.false_ne_true ((test b b).mp h), (test d b).mpr rfl⟩

end Astra.FourOffers097
