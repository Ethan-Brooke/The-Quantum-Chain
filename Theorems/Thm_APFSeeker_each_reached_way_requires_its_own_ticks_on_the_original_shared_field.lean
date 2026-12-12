/-
APF research tree candidate, December 11, 2026
name: APFSeeker_each_reached_way_requires_its_own_ticks_on_the_original_shared_field
title: Causal attribution of each reached coordinate to native ticks on that way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The installed OneWorld constructor actions, the original support-neighbor lemma, the reached signed B06 field and its native laps.
statement: Every executed typed word obeys each coordinate's own propagation bound. The off-home corner reached on the original complete trial requires at least three ticks of the corresponding way.
-/
import Definitions.Def_APFSeeker_TheNumberOfNativeTicksOnEachWayOfAnOriginalWord
import Definitions.Def_APFSeeker_TheReciprocalAddressedProbeAfterEitherOriginalFieldLap
import Theorems.Thm_APFSeeker_the_original_served_joint_admits_both_local_field_laps_and_requires_two_product_terms
import Theorems.Thm_APFSeeker_the_original_flight_reaches_its_sharp_support_and_its_profile_determines_depth_at_every_clock

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (zeroJ JField tickFirst tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField behind ahead)
open APFOne.TicksBeforePair (site)
open Seeker.Coupling (height neighbors)
open Seeker.Match128 (finished prepared word key)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Pair083 (named83)
open Seeker.Probe131 (corner)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies)
open APFOne.OccupiedFlight (charge)
namespace Seeker.Travel131

private theorem fromFirst (k : Fin 3) (F : JField) (p q : V3)
    (a : F (behind k p) q = zeroJ) (b : F (ahead k p) q = zeroJ) :
    tickFirst k F p q = zeroJ := by
  simp only [tickFirst,tickField,a,b]
  rfl

private theorem fromSecond (k : Fin 3) (F : JField) (p q : V3)
    (a : F p (behind k q) = zeroJ) (b : F p (ahead k q) = zeroJ) :
    tickSecond k F p q = zeroJ := by
  simp only [tickSecond,tickField,a,b]
  rfl

private theorem zeroMake (who s : Bool) (r p q : V3) (F : JField) (h : F p q = zeroJ) :
    TwoWaysGrid.madeF who r s F p q = zeroJ := by
  cases who
  · change (if q = r then _ else _) = _
    split
    · rename_i e
      subst r
      rw [h]
      cases s <;> rfl
    · rfl
  · change (if p = r then _ else _) = _
    split
    · rename_i e
      subst r
      rw [h]
      cases s <;> rfl
    · rfl

private theorem zeroPair (s : Bool) (r p q : V3) (F : JField) (h : F p q = zeroJ) :
    TwoWaysGrid.madePairF r s F p q = zeroJ := by
  unfold TwoWaysGrid.madePairF TwoWaysGrid.onlyAtJ
  split
  · rename_i e
    rcases e with ⟨rfl,e⟩
    subst q
    rw [h]
    cases s <;> rfl
  · rfl

private theorem below (k : Fin 3) (p : V3) : height (behind k p) = height p - 1 := (neighbors p k).1

private theorem above (k : Fin 3) (p : V3) : height (ahead k p) = height p + 1 := (neighbors p k).2

theorem fragment (which : Bool) {g h : Ctx} (f : Fr g h) (x : St g) (n : ℤ)
    (hx : bounded which n x.1.2) :
    bounded which (n + (ticksIn which f : ℕ)) (act f x).1.2 := by
  cases f with
  | marks a f => simpa only [act,ticksIn,Nat.cast_zero,add_zero] using hx
  | knockBoth a =>
    intro p q far
    change turnJ (x.1.2 p q) = _
    rw [hx p q (by simpa [ticksIn,gridTicks] using far)]
    rfl
  | grid ctx f =>
    cases f with
    | rd w p s => simpa only [act,TiedGrid.act,ticksIn,gridTicks,Nat.cast_zero,add_zero] using hx
    | rdPair p s => simpa only [act,TiedGrid.act,ticksIn,gridTicks,Nat.cast_zero,add_zero] using hx
    | mk w r s =>
      intro p q far
      exact zeroMake w s r p q x.1.2 (hx p q (by simpa [ticksIn,gridTicks] using far))
    | mkPair r s =>
      intro p q far
      exact zeroPair s r p q x.1.2 (hx p q (by simpa [ticksIn,gridTicks] using far))
    | tick1 =>
      intro p q far
      apply fromFirst
      all_goals
        apply hx
        cases which <;> simp [ticksIn,gridTicks,below,above] at far ⊢ <;> omega
    | tick2 =>
      intro p q far
      apply fromSecond
      all_goals
        apply hx
        cases which <;> simp [ticksIn,gridTicks,below,above] at far ⊢ <;> omega

theorem propagated (which : Bool) {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (ran : Executes step w x y) (n : ℤ) (hx : bounded which n x.1.2) :
    bounded which (n + (ticks which w : ℕ)) y.1.2 := by
  induction w generalizing n with
  | nil => cases ran; simpa [ticks] using hx
  | cons f w ih =>
    obtain ⟨z,⟨_,rfl⟩,later⟩ := ran
    simpa only [ticks,Nat.cast_add,add_assoc] using
      ih later (n + (ticksIn which f : ℕ)) (fragment which f x n hx)

theorem atSource (b which : Bool) (m : Seeker.Contact.Memory) :
    bounded which 0 (finished b m).1.2 := by
  intro p q far
  rw [Match128.finishedField128,onlyAtJ]
  split
  · rename_i e
    rcases e with ⟨rfl,rfl⟩
    cases which <;> change (0 : ℤ) < 0 at far <;> omega
  · rfl

theorem atCorner (b which : Bool) (m : Seeker.Contact.Memory) :
    (afterLap which (finished b m)).1.2 (if which then corner else site)
      (if which then site else corner) ≠ zeroJ := by
  cases which
  · change tickSecond 0 (tickSecond 2 (tickSecond 1 (finished b m).1.2)) site corner ≠ _
    rw [Match128.finishedField128]
    cases b <;> decide +kernel
  · change tickFirst 0 (tickFirst 2 (tickFirst 1 (finished b m).1.2)) corner site ≠ _
    rw [Match128.finishedField128]
    cases b <;> decide +kernel

theorem necessary (b which : Bool) (m : Seeker.Contact.Memory) {h : Ctx}
    (v : Word Fr gTwo h) {z : St h} (ran : Executes step v (finished b m) z)
    (live : z.1.2 (if which then corner else site) (if which then site else corner) ≠ zeroJ) :
    3 ≤ ticks which v := by
  have lim := propagated which v ran 0 (atSource b which m)
  by_contra! small
  apply live
  apply lim
  cases which <;> simp [height,corner] <;> omega

theorem lapCounts (which : Bool) : ticks which (lap which) = 3 ∧ ticks (!which) (lap which) = 0 := by
  cases which <;> decide

/-- A native making at the marker can open only after three actual ticks of that way.
    Its other coordinate and every intervening native operation are unrestricted. -/
theorem necessaryForMake (b which : Bool) (m : Seeker.Contact.Memory) {h : Ctx}
    (v : Word Fr gTwo h) {s : St h} (ran : Executes step v (finished b m) s)
    (ready : TwoWaysGrid.openAt which corner true s.1.2) : 3 ≤ ticks which v := by
  have bound := propagated which v ran 0 (atSource b which m)
  by_contra! small
  cases which
  · obtain ⟨p,hp⟩ := ready
    have empty := bound p corner (by simp [height,corner]; omega)
    rw [empty] at hp
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at hp
  · obtain ⟨q,hq⟩ := ready
    have empty := bound corner q (by simp [height,corner]; omega)
    rw [empty] at hq
    exact hq rfl

/-- The separately designated one-modulator alignment in the prior reduced B06 example
    never appears as a context of the named full history and either lap. -/
theorem otherSourceOutside (C : NNReal) (hr : Respects C) (p : V3) (which : Bool) :
    (∀ a ∈ APFOne.actualJoint C hr p,
      a.1.2.dims.1 + 1 ∉ arities (word.append (lap which))) ∧
    (∀ n ∈ arities (word.append (lap which)), n = 2) := by
  have allTwo : (arities (word.append (lap which))).all (· == 2) = true := by
    cases which <;> decide +kernel
  have onlyTwo : ∀ n ∈ arities (word.append (lap which)), n = 2 := by
    simpa using List.all_eq_true.mp allTwo
  refine ⟨?_,onlyTwo⟩
  intro a ha cut
  have ea := Set.mem_singleton_iff.mp ha
  subst a
  have bad := onlyTwo _ cut
  change 1 = 2 at bad
  omega

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b which : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := finished b named83
    let z := afterLap which y
    let w := word.append (lap which)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared b named83) y ∧
    InClass C gTwo (prepared b named83) Derivation.sameWord.val ∧
    satisfies C hr y ∧ Executes step w x z ∧ satisfies C hr z ∧
    charge w = insert key keys ∧ (∀ ε, Price086.bill86 ε w = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    z.1.2 (if which then corner else site) (if which then site else corner) ≠ zeroJ ∧
    (∀ {h : Ctx} (v : Word Fr gTwo h) {s : St h}, Executes step v y s →
      s.1.2 (if which then corner else site) (if which then site else corner) ≠ zeroJ →
      3 ≤ ticks which v) ∧
    (∀ {j : Ctx} (v : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append v⟩ ↔
      (∃ t, Executes step v z t) ∧ calibration gTwo (insert key keys ∪ charge v) ≤ cap C gTwo) := by
  intro x y z w
  obtain ⟨a,d,s,i,t,r,f,p,e,c,tail⟩ := FieldLap130.named C hc hr b which
  refine ⟨a,d,s,i,t,r,f,p,e,c,atCorner b which named83,?_,tail⟩
  intro h v s ran hit
  exact necessary b which named83 v ran hit

end Seeker.Travel131
