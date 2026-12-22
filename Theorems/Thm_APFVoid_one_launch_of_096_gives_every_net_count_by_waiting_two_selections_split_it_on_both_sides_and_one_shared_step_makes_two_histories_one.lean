/-
name: APFVoid_one_launch_of_096_gives_every_net_count_by_waiting_two_selections_split_it_on_both_sides_and_one_shared_step_makes_two_histories_one
title: One launch of 096 gives every net count by waiting, two selections split it on both sides, and one shared step makes two histories one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/multiplicity_096 and opposite_deletion, 22 December 2026, on his yes of 09:46 to MSG builder 615; research,
 carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. After the original service of 096, each lap is three ticks at no added address. On the upper row the amplitude at each heading is four
    times a power of i times the difference of two counts of paths.
 2. realizesEveryCount: for every whole number r, r + 2 laps give 4ir at one heading; the terminal word there runs exactly when r is not nought,
    at five addresses.
 3. lastSplit, firstSplitAtEitherTest: selecting at the last lap, or at the first, splits the amplitude into two that add, at every size.
 4. commonBudgetFourLaps: at four laps each of the four trials with both selections runs at seven addresses, and with neither no capacity
    lets the test run.
 5. earlierSeparator, bothFinishAtFive, genuineLoss: two histories that a paid test tells apart end, after one shared terminal word at five
    addresses, in the same whole room, and every paid continuation then agrees.
note: Void: the signed sizes are coordinates of the field; the terminal word tells nought from not nought. The launch is on the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. The flat relay is supplied. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheLapsAfterTheServiceOf096TheirFieldsTheTerminalWordAndTheTwoSelections

set_option autoImplicit false

namespace Astra.EmissionMultiplicity
noncomputable section

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.MarkGrid (tickField)

open APFPaper6.TwoWaysGrid (zeroJ onlyAtJ)

open APFOne

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (lapRuns91 move91 flightWord91)

open Seeker.Derivation (flatFinish)

open APFPaper1.Continuation

open APFOne.OccupiedFlight (charge charge_append)

@[simp] private theorem frontNil : front nil4 = 0 := by apply Complex.ext <;> simp [front,nil4]

@[simp] private theorem backNil : back nil4 = 0 := by apply Complex.ext <;> simp [back,nil4]

private theorem tickZero (k : Fin 3) (f : Row) (p : V3)
    (h : f (MarkGrid.behind k p) = nil4) (j : f (MarkGrid.ahead k p) = nil4) :
    tickField k f p = nil4 := by simp [tickField, h, j, nil4, MarkWorld.relay]

private theorem afterY {f : Row} {a b : ℤ} (h : bound f a b) : bound (tickField 1 f) a b := by
  intro x y z e
  exact tickZero _ _ _ (h x (y-1) z e) (h x (y+1) z e)

private theorem afterZ {f : Row} {a b : ℤ} (h : bound f a b) : bound (tickField 2 f) a (b+1) := by
  intro x y z e
  exact tickZero _ _ _ (h x y (z-1) (by omega)) (h x y (z+1) (by omega))

private theorem afterX {f : Row} {a b : ℤ} (h : bound f a b) : bound (tickField 0 f) (a+1) b := by
  intro x y z e
  exact tickZero _ _ _ (h (x-1) y z (by omega)) (h (x+1) y z (by omega))

private theorem relFront (v : Num4) : front (MarkWorld.relay v) = front v + Complex.I * back v := by
  apply Complex.ext <;> simp [front,back,MarkWorld.relay, Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]
  ring

private theorem relBack (v : Num4) : back (MarkWorld.relay v) = front v - Complex.I * back v := by
  apply Complex.ext <;> simp [front,back,MarkWorld.relay, Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im]

private theorem frontTick (k : Fin 3) (f : Row) (p : V3) :
    front (tickField k f p) = front (f (MarkGrid.behind k p)) + Complex.I * back (f (MarkGrid.behind k p)) :=
  relFront _

private theorem backTick (k : Fin 3) (f : Row) (p : V3) :
    back (tickField k f p) = front (f (MarkGrid.ahead k p)) - Complex.I * back (f (MarkGrid.ahead k p)) :=
  relBack _

private theorem faceStep {f : Row} {a b : ℤ} (h : bound f a b) (y : ℤ) :
    let L := f (pt a (y-1) b)
    let R := f (pt a (y+1) b)
    front (lap f (pt (a+1) y (b+1))) =
      (front L + Complex.I * back L) + Complex.I * (front R - Complex.I * back R) ∧
    back (lap f (pt (a+1) y (b+1))) = 0 := by
  dsimp only
  let g := tickField 1 f
  let t := tickField 2 g
  have hg := afterY h
  have ht := afterZ hg
  have xprev : MarkGrid.behind 0 (pt (a+1) y (b+1)) = pt a y (b+1) := by simp [MarkGrid.behind,pt]
  have zprev : MarkGrid.behind 2 (pt a y (b+1)) = pt a y b := by simp [MarkGrid.behind,pt]
  have znext : g (MarkGrid.ahead 2 (pt a y (b+1))) = nil4 := hg a y ((b+1)+1) (Or.inr (by omega))
  have xnext : t (MarkGrid.ahead 0 (pt (a+1) y (b+1))) = nil4 := ht ((a+1)+1) y (b+1) (Or.inl (by omega))
  have f0 := frontNil
  have b0 := backNil
  change front (tickField 0 t _) = _ ∧ back (tickField 0 t _) = 0
  constructor
  · rw [frontTick,xprev]
    change front (tickField 2 g _) + _ * back (tickField 2 g _) = _
    rw [frontTick 2 g,backTick 2 g,zprev,znext,f0,b0]
    simp only [mul_zero,sub_zero,add_zero]
    change front (tickField 1 f _) + _ * back (tickField 1 f _) = _
    rw [frontTick,backTick]
    rfl
  · rw [backTick,xnext,f0,b0]; simp

private theorem fieldBound (n : ℕ) : bound (field n) n n := by
  induction n with
  | zero =>
    intro x y z h
    have ne : pt x y z ≠ site := by
      intro e
      have ex := congrArg V3.x e
      have ez := congrArg V3.z e
      change x = 0 at ex
      change z = 0 at ez
      omega
    simp [field,seed,ne]
  | succ n ih => exact afterX (afterZ (afterY ih))

private theorem backZero (n : ℕ) (k : ℤ) : back (field (n+1) (point (n+1) k)) = 0 :=
  (faceStep (fieldBound n) _).2

private theorem next (n : ℕ) (k : ℤ) :
    front (field (n+2) (point (n+2) k)) =
      front (field (n+1) (point (n+1) k)) +
      Complex.I * front (field (n+1) (point (n+1) (k-1))) := by
  let y : ℤ := (n:ℤ)+2-2*k
  have l : pt (n+1) (y-1) (n+1) = point (n+1) k := by unfold point y; congr 1; push_cast; ring
  have r : pt (n+1) (y+1) (n+1) = point (n+1) (k-1) := by unfold point y; congr 1; push_cast; ring
  have e := (faceStep (fieldBound (n+1)) y).1
  change front (field (n+2) (point (n+2) k)) =
    (front (field (n+1) (pt (n+1) (y-1) (n+1))) + _ * back _) + _ * (front _ - _ * back _) at e
  push_cast at e
  change front (field (n+2) (point (n+2) k)) = _ 
  simpa only [l,r,backZero,mul_zero,add_zero,sub_zero] using e

private theorem seedFace (k : ℤ) :
    front (field 1 (point 1 k)) = 4 * Complex.I ^ k * (imbalance 0 k : ℂ) := by
  have e := (faceStep (fieldBound 0) (1-2*k)).1
  change front (field 1 (point 1 k)) = _ at e
  rw [e]
  by_cases h0 : k=0
  · subst k; norm_num [field,seed,site,pt,front,back,imbalance,ways,nil4,Complex.ext_iff]
  by_cases h1 : k=1
  · subst k; norm_num [field,seed,site,pt,front,back,imbalance,ways,nil4,Complex.ext_iff,Complex.mul_re,Complex.mul_im]
  have ne1 : pt 0 (1-2*k-1) 0 ≠ site := by intro eq; have := congrArg V3.y eq; change 1-2*k-1=0 at this; omega
  have ne2 : pt 0 (1-2*k+1) 0 ≠ site := by intro eq; have := congrArg V3.y eq; change 1-2*k+1=0 at this; omega
  have h2 : k-1 ≠ 0 := by omega
  simp only [field,seed,Nat.cast_zero,if_neg ne1,if_neg ne2,imbalance,ways,if_neg h0,if_neg h2]
  simp

/-- The exact signed path count of the native three-axis relay on the exposed face. -/
theorem signedPaths (n : ℕ) (k : ℤ) :
    front (field (n+1) (point (n+1) k)) = 4 * Complex.I ^ k * (imbalance n k : ℂ) := by
  induction n generalizing k with
  | zero => exact seedFace k
  | succ n ih =>
    rw [next,ih,ih]
    have ph : Complex.I ^ k = Complex.I * Complex.I ^ (k-1) := by
      conv_lhs => rw [show k = 1+(k-1) by omega,zpow_add₀ Complex.I_ne_zero,zpow_one]
    have coeff : imbalance (n+1) k = imbalance n k + imbalance n (k-1) := by
      simp only [imbalance,ways,Nat.cast_add]; omega
    rw [coeff,Int.cast_add,ph]
    ring

private theorem waysNegative (n : ℕ) (k : ℤ) (h : k < 0) : ways n k = 0 := by
  induction n generalizing k with
  | zero => simp [ways,show k ≠ 0 by omega]
  | succ n ih => rw [ways,ih k h,ih (k-1) (by omega),Nat.zero_add]

private theorem waysZero (n : ℕ) : ways n 0 = 1 := by
  induction n with
  | zero => simp [ways]
  | succ n ih => rw [ways,ih,waysNegative n _ (by decide),Nat.add_zero]

theorem countsChoices (n k : ℕ) : ways n k = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [ways]
    omega
  | succ n ih =>
    cases k with
    | zero => simp [waysZero]
    | succ k =>
      rw [ways,Nat.cast_succ,add_sub_cancel_right,← Nat.cast_succ,ih,ih,Nat.choose_succ_succ,Nat.add_comm]

private theorem reflected (n : ℕ) (k : ℤ) : ways n ((n:ℤ)-k) = ways n k := by
  induction n generalizing k with
  | zero => simp [ways]
  | succ n ih =>
    rw [ways,ways,Nat.cast_succ,show (n:ℤ)+1-k = n-(k-1) by omega,
      show (n:ℤ)-(k-1)-1 = n-k by omega,ih,ih,Nat.add_comm]

theorem centerCancels (r : ℕ) : imbalance (2*r+1) (r+1) = 0 := by
  have e := reflected (2*r+1) ((r:ℤ)+1)
  push_cast at e
  have h : (2:ℤ)*r+1-(r+1) = r := by ring
  rw [h] at e
  simp [imbalance,← e]

theorem oneBackward (n : ℕ) : imbalance n 1 = (n:ℤ)-1 := by
  rw [imbalance,show (1:ℤ)-1 = 0 from rfl,waysZero]
  have e := countsChoices n 1
  simpa using congrArg (fun a : ℕ => (a:ℤ)-1) e

private theorem service : Executes step Seeker.Coupling.trial source kept := by
  exact (Seeker.Domain089.namedFirst89 3 (by norm_num)
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 3 (by norm_num)) false).2.2.2.2.1

private theorem runFromKept (n : ℕ) : Executes step (run n) kept (state n) ∧ charge (run n) = ∅ := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := lapRuns91 (state n) (state (n+1))
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,h.1.mpr rfl⟩,
      by rw [run,charge_append,ih.2,h.2,Finset.union_empty]⟩

theorem launch (n : ℕ) : Executes step (serviceRun n) source (state n) ∧ charge (serviceRun n) = keys := by
  have h := runFromKept n
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,service,h.1⟩,
    by rw [serviceRun,charge_append,Seeker.Coupling.cost.2.1,h.2,Finset.union_empty]⟩

private theorem rowIsField (n : ℕ) : (fun q => ((state n).1.2 site q).1) = field n := by
  induction n with
  | zero =>
    have loc : kept.1.2 = onlyAtJ site site
        (CornerScalar.joint Seeker.Derivation.zeroGain TwoWays.singlet) := by
      change CornerScalar.field _ (onlyAtJ site site TwoWays.singlet) = _
      rw [CornerScalar.localized]
    funext q
    change (kept.1.2 site q).1 = seed q
    rw [loc]
    by_cases eq : q=site
    · subst q; simp only [seed,onlyAtJ,if_true,and_self]; rfl
    · simp [seed,onlyAtJ,eq,zeroJ,nil4]
  | succ n ih => exact congrArg lap ih

theorem physicalCount (n : ℕ) (k : ℤ) :
    front (((state (n+1)).1.2 site (point (n+1) k)).1) =
      4 * Complex.I ^ k * (imbalance n k : ℂ) := by
  rw [← signedPaths n k,← rowIsField (n+1)]

private theorem visible (v : Num4) : MarkWorld.SideOpen true v ↔ front v ≠ 0 := by
  change (v.r ≠ 0 ∨ v.x ≠ 0) ↔ front v ≠ 0
  simp [front,Complex.ext_iff]; tauto

private theorem outerLive (n : ℕ) : front (((state (n+1)).1.2 site (point (n+1) 0)).1) ≠ 0 := by
  rw [physicalCount]
  simp [imbalance,waysZero,waysNegative n (-1) (by decide)]

private theorem selectRuns (n : ℕ) : runs selectRow (state (n+1)) := by
  refine ⟨point (n+1) 0,?_⟩
  intro e
  have h := congrArg front e
  exact outerLive n (h.trans frontNil)

private theorem probeRuns (s : Room) (q : V3) :
    runs (probe q) (act selectRow s) ↔ front ((s.1.2 site q).1) ≠ 0 := by
  change (∃ p, TwoWays.secondOpen true (TwoWaysGrid.madeFirstF site true s.1.2 p q)) ↔ _
  constructor
  · rintro ⟨p,h⟩
    by_cases eq : p=site
    · subst p
      apply (visible _).mp
      simpa [TwoWaysGrid.madeFirstF,TwoWays.gainFirst,TwoWays.secondOpen,MarkWorld.SideOpen] using h
    · simp [TwoWaysGrid.madeFirstF,eq,zeroJ,TwoWays.secondOpen,MarkWorld.SideOpen] at h
  · intro h; refine ⟨site,?_⟩
    simpa [TwoWaysGrid.madeFirstF,TwoWays.gainFirst,TwoWays.secondOpen,MarkWorld.SideOpen] using (visible _).mpr h

theorem testExecutes (n : ℕ) (k : ℤ) :
    (∃ t, Executes step (test n k) source t) ↔ imbalance n k ≠ 0 := by
  let s := state (n+1)
  let p := point (n+1) k
  have h : (∃ t, Executes step (test n k) source t) ↔ runs (probe p) (act selectRow s) := by
    constructor
    · rintro ⟨t,e⟩
      obtain ⟨v,hv,z⟩ := (executes_append step _ _ _ _).mp e
      have eq := (Seeker.Pair083.reached83 _ hv).symm.trans (Seeker.Pair083.reached83 _ (launch (n+1)).1)
      subst v
      obtain ⟨a,⟨_,rfl⟩,b,⟨hb,rfl⟩,_⟩ := z
      exact hb
    · intro yes
      exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(launch (n+1)).1,
        _,⟨selectRuns n,rfl⟩,_,⟨yes,rfl⟩,rfl⟩⟩
  rw [h,probeRuns,physicalCount]
  simp [zpow_ne_zero k Complex.I_ne_zero]

private theorem fresh (w : Bool) (p : V3) : addr w p ∉ keys := by
  change addr w p ∉ resource gTwo (pKeepTwo site).val
  rw [ServingMotion.original_records]
  simp [addr,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]

theorem wholeRecords (n : ℕ) (k : ℤ) :
    charge (test n k) = insert (addr true site) (insert (addr false (point (n+1) k)) keys) := by
  rw [test,charge_append,(launch _).2]
  change keys ∪ ({addr true site} ∪ ({addr false (point (n+1) k)} ∪ ∅)) = _
  ext r; simp

theorem five (n : ℕ) (k : ℤ) : (charge (test n k)).card = 5 := by
  have ne : addr true site ≠ addr false (point (n+1) k) := by
    simp [addr,inlE,TiedGrid.wayRec,TwoWaysGrid.recAt]
  rw [wholeRecords,Finset.card_insert_of_notMem (by simp [ne,fresh]),
      Finset.card_insert_of_notMem (fresh _ _)]
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide +kernel

/-- Full original budget guard and full original execution guard, from the common start. -/
theorem paidTest (n : ℕ) (k : ℤ) :
    InClass 3 gTwo source ⟨gTwo,test n k⟩ ↔ imbalance n k ≠ 0 := by
  constructor
  · exact fun h => (testExecutes n k).mp h.1
  · intro h
    refine ⟨(testExecutes n k).mpr h,?_⟩
    change ((charge (test n k)).card : NNReal) ≤ 3 + ((1+1 : ℕ) : NNReal)
    rw [five]; norm_num

theorem centerBlocked (r : ℕ) :
    ¬InClass 3 gTwo source ⟨gTwo,test (2*r+1) (r+1)⟩ := by
  rw [paidTest,centerCancels]; simp

theorem unitsAtOneBackward (n : ℕ) :
    front (((state (n+1)).1.2 site (point (n+1) 1)).1) =
      4 * Complex.I * ((n:ℂ)-1) := by
  rw [physicalCount,oneBackward]; simp

private theorem branchOpen (minus : Bool) : runs (probe (point 1 (branchIndex minus))) (state 1) := by
  refine ⟨site,Or.inl ((visible _).mpr ?_)⟩
  have h := physicalCount 0 (branchIndex minus)
  change front (((state (0+1)).1.2 site _).1) ≠ 0
  rw [h]
  cases minus <;> norm_num [branchIndex,imbalance,ways,Complex.I_ne_zero]

theorem branchReached (minus : Bool) (n : ℕ) : Executes step (armRun minus n) source (armState minus n) := by
  have firstRun : Executes step ((serviceRun 1).append (.single (probe (point 1 (branchIndex minus)))))
      source (armState minus 0) :=
    (executes_append step _ _ _ _).mpr ⟨_,(launch 1).1,_,⟨branchOpen minus,rfl⟩,rfl⟩
  apply (executes_append step _ _ _ _).mpr
  refine ⟨_,firstRun,?_⟩
  induction n with
  | zero => rfl
  | succ n ih => exact (executes_append step _ _ _ _).mpr ⟨_,ih,(lapRuns91 _ _).1.mpr rfl⟩

private theorem firstMask (minus : Bool) (q : V3) :
    armRow minus 0 q = if q = point 1 (branchIndex minus) then
      MarkWorld.partOn true (((state 1).1.2 site q).1) else nil4 := by
  change (TwoWaysGrid.madeSecondF _ true _ site q).1 = _
  by_cases e : q = point 1 (branchIndex minus)
  · subst q; simp [TwoWaysGrid.madeSecondF,TwoWays.gainSecond]
  · simp [TwoWaysGrid.madeSecondF,e,zeroJ,nil4]

private theorem branchBound (minus : Bool) (n : ℕ) : bound (armRow minus n) (n+1) (n+1) := by
  induction n with
  | zero =>
    intro x y z h
    have ne : pt x y z ≠ point 1 (branchIndex minus) := by
      intro e
      have a := congrArg V3.x e
      have b := congrArg V3.z e
      change x = 1 at a
      change z = 1 at b
      omega
    rw [firstMask,if_neg ne]
  | succ n ih => exact afterX (afterZ (afterY ih))

/-- Two alternative real makings at the first lap. Each isolates one sign of the
    path count on the tested face. During the unmarked run neither making occurs. -/
theorem branchCount (minus : Bool) (n : ℕ) (k : ℤ) :
    let v := armRow minus n (point (n+1) k)
    front v = 4 * Complex.I ^ k * ((branchSign minus : ℤ) : ℂ) *
      (ways n (k-branchIndex minus) : ℂ) ∧ back v = 0 := by
  dsimp only
  induction n generalizing k with
  | zero =>
    rw [firstMask]
    by_cases eq : k = branchIndex minus
    · subst k; rw [if_pos rfl]
      constructor
      · change front (((state 1).1.2 site _).1) = _
        rw [physicalCount 0]
        cases minus <;> norm_num [branchSign,branchIndex,ways,imbalance]
      · change back nil4 = 0; exact backNil
    · have qne : point 1 k ≠ point 1 (branchIndex minus) := by
        intro e; have h := congrArg V3.y e
        change 1-2*k = 1-2*branchIndex minus at h
        omega
      rw [if_neg qne,frontNil,backNil]
      simp [ways,show k-branchIndex minus ≠ 0 by omega]
  | succ n ih =>
    let y : ℤ := (n:ℤ)+2-2*k
    have l : pt (n+1) (y-1) (n+1) = point (n+1) k := by unfold point y; congr 1; push_cast; ring
    have r : pt (n+1) (y+1) (n+1) = point (n+1) (k-1) := by unfold point y; congr 1; push_cast; ring
    have e := faceStep (branchBound minus n) y
    change front (armRow minus (n+1) (point (n+2) k)) = _ ∧ back (armRow minus (n+1) (point (n+2) k)) = 0 at e
    refine ⟨?_,e.2⟩
    rw [e.1,l,r,(ih k).1,(ih k).2,(ih (k-1)).1,(ih (k-1)).2]
    have ph : Complex.I ^ k = Complex.I * Complex.I ^ (k-1) := by
      conv_lhs => rw [show k = 1+(k-1) by omega,zpow_add₀ Complex.I_ne_zero,zpow_one]
    rw [ways,Nat.cast_add,show k-branchIndex minus-1 = k-1-branchIndex minus by omega,ph]
    ring

theorem combineAtReceiver (n : ℕ) (k : ℤ) :
    front (((state (n+1)).1.2 site (point (n+1) k)).1) =
      front (armRow false n (point (n+1) k)) + front (armRow true n (point (n+1) k)) := by
  rw [physicalCount,(branchCount false n k).1,(branchCount true n k).1]
  simp [imbalance,branchSign,branchIndex]
  ring

private theorem maskAt (s : Room) (u q : V3) :
    upperRow (act (probe u) s) q = if q = u then MarkWorld.partOn true (upperRow s q) else nil4 := by
  change (TwoWaysGrid.madeSecondF _ true _ site q).1 = _
  by_cases e : q = u
  · subst q; simp [TwoWaysGrid.madeSecondF,TwoWays.gainSecond]; rfl
  · simp [TwoWaysGrid.madeSecondF,e,zeroJ,nil4]

private theorem lastGeometry (s : Room) (n : ℕ) (k : ℤ) (h : bound (upperRow s) (n+1) (n+1)) :
    let L := upperRow s (point (n+1) k)
    let R := upperRow s (point (n+1) (k-1))
    front (upperRow (move91 s) (point (n+2) k)) =
       (front L + Complex.I * back L) + Complex.I * (front R - Complex.I * back R) := by
  let y : ℤ := (n:ℤ)+2-2*k
  have l : pt (n+1) (y-1) (n+1) = point (n+1) k := by unfold point y; congr 1; push_cast; ring
  have r : pt (n+1) (y+1) (n+1) = point (n+1) (k-1) := by unfold point y; congr 1; push_cast; ring
  have out : pt ((n:ℤ)+1+1) y ((n:ℤ)+1+1) = point (n+2) k := by
    unfold point y; push_cast; congr 1
  change front (lap (upperRow s) (point (n+2) k)) = _
  simpa only [l,r,out] using (faceStep h y).1

private theorem maskBound (s : Room) (n : ℕ) (j : ℤ) :
    bound (upperRow (act (probe (point (n+1) j)) s)) (n+1) (n+1) := by
  intro x y z outside
  rw [maskAt,if_neg]
  intro e
  have ex := congrArg V3.x e
  have ez := congrArg V3.z e
  change x = (↑(n+1):ℤ) at ex
  change z = (↑(n+1):ℤ) at ez
  omega

private theorem currentSplit (s : Room) (n : ℕ) (k : ℤ) (h : bound (upperRow s) (n+1) (n+1))
    (left : back (upperRow s (point (n+1) k)) = 0)
    (right : back (upperRow s (point (n+1) (k-1))) = 0) :
    let u := point (n+1) k
    let v := point (n+1) (k-1)
    let out := point (n+2) k
    (front (upperRow (screenedLap s u) out) = front (upperRow s u)) ∧
    (front (upperRow (screenedLap s v) out) = Complex.I * front (upperRow s v)) ∧
    (front (upperRow (move91 s) out) =
      front (upperRow (screenedLap s u) out) + front (upperRow (screenedLap s v) out)) := by
  dsimp only
  have uv : point (n+1) k ≠ point (n+1) (k-1) := by
    intro e; have j := congrArg V3.y e
    change (↑(n+1):ℤ)-2*k = (↑(n+1):ℤ)-2*(k-1) at j
    omega
  have low : ∀ z, front (MarkWorld.partOn true z) = front z := fun _ => rfl
  have high : ∀ z, back (MarkWorld.partOn true z) = 0 := fun _ => backNil
  have a := lastGeometry _ n k (maskBound s n k)
  have b := lastGeometry _ n k (maskBound s n (k-1))
  simp only [maskAt,ite_true,if_neg uv,if_neg uv.symm,low,high,frontNil,backNil,
    mul_zero,add_zero,sub_zero,zero_add] at a b
  refine ⟨a,b,?_⟩
  unfold screenedLap
  rw [a,b,lastGeometry _ _ _ h,left,right]; simp

/-- Both choices of preparation, and also the unmarked preparation, obey the terminal split. -/
theorem lastSplit (n : ℕ) (k : ℤ) :
    (front (upperRow (state (n+2)) (point (n+2) k)) =
      readAfterCut (state (n+1)) n k false + readAfterCut (state (n+1)) n k true) ∧
    (∀ sign, front (upperRow (armState sign (n+1)) (point (n+2) k)) =
      readAfterCut (armState sign n) n k false + readAfterCut (armState sign n) n k true) := by
  constructor
  · have rowEq : upperRow (state (n+1)) = field (n+1) := rowIsField _
    have bnd : bound (upperRow (state (n+1))) (n+1) (n+1) := by rw [rowEq]; exact fieldBound _
    have bk (j : ℤ) : back (upperRow (state (n+1)) (point (n+1) j)) = 0 := by rw [rowEq]; exact backZero _ _
    rw [show state (n+2) = move91 (state (n+1)) from rfl]
    simpa [readAfterCut,branchIndex] using
      (currentSplit _ n k bnd (bk k) (bk (k-1))).2.2
  · intro sign
    rw [show armState sign (n+1) = move91 (armState sign n) from rfl]
    simpa [readAfterCut,branchIndex] using
      (currentSplit _ n k (branchBound sign n) (branchCount sign n k).2 (branchCount sign n (k-1)).2).2.2

theorem fourReadings (n : ℕ) (k : ℤ) :
    front (upperRow (state (n+2)) (point (n+2) k)) =
      (readAfterCut (armState false n) n k false + readAfterCut (armState false n) n k true) +
      (readAfterCut (armState true n) n k false + readAfterCut (armState true n) n k true) :=
  (combineAtReceiver (n+1) k).trans
    (congrArg₂ (· + ·) ((lastSplit n k).2 false) ((lastSplit n k).2 true))

private theorem cutReading (s : Room) (n : ℕ) (k : ℤ) (b : Bool)
    (h : bound (upperRow s) (n+1) (n+1))
    (bk : ∀ j, back (upperRow s (point (n+1) j)) = 0) :
    readAfterCut s n k b =
      (if b then Complex.I else 1) * front (upperRow s (prepoint n k b)) := by
  have e := currentSplit _ n k h (bk k) (bk (k-1))
  cases b
  · simpa [readAfterCut,prepoint,branchIndex] using e.1
  · simpa [readAfterCut,prepoint,branchIndex] using e.2.1

private theorem boundFull (n : ℕ) : bound (upperRow (state (n+1))) (n+1) (n+1) := by
  change bound (fun q => ((state (n+1)).1.2 site q).1) _ _
  rw [rowIsField]; exact fieldBound _

private theorem backFull (n : ℕ) (k : ℤ) : back (upperRow (state (n+1)) (point (n+1) k)) = 0 := by
  have h : upperRow (state (n+1)) = field (n+1) := rowIsField _
  rw [h]; exact backZero n k

private theorem cutArm (a b : Bool) (n : ℕ) (k : ℤ) : readAfterCut (armState a n) n k b =
    (if b then Complex.I else 1) * front (armRow a n (prepoint n k b)) :=
  cutReading _ n k b (branchBound a n) (fun j => (branchCount a n j).2)

theorem firstSplitAtEitherTest (n : ℕ) (k : ℤ) (b : Bool) :
    readAfterCut (state (n+1)) n k b =
      readAfterCut (armState false n) n k b + readAfterCut (armState true n) n k b := by
  rw [cutReading _ n k b (boundFull n) (backFull n),cutArm,cutArm]
  unfold prepoint
  rw [← mul_add,← combineAtReceiver]; rfl

private theorem terminalLive (s : Room) (q : V3) (h : front (upperRow s q) ≠ 0) :
    ∃ t, Executes step (terminalWord q) s t := by
  have row : runs selectRow s := by
    refine ⟨q,?_⟩; intro e; exact h ((congrArg front e).trans frontNil)
  exact ⟨_,_,⟨row,rfl⟩,_,⟨(probeRuns s q).mpr h,rfl⟩,rfl⟩

theorem bothCutsLive (a b : Bool) (n : ℕ) (k : ℤ)
    (h : readAfterCut (armState a n) n k b ≠ 0) :
    ∃ t, Executes step (bothCuts a b n k) source t := by
  let s := armState a n
  let q := prepoint n k b
  have seen : front (armRow a n q) ≠ 0 := by
    intro bad; apply h; rw [cutArm]; change _ * front (armRow a n q) = 0; rw [bad,mul_zero]
  have openHere : runs (probe q) s := ⟨site,Or.inl ((visible _).mpr seen)⟩
  obtain ⟨z,finalRun⟩ := terminalLive (screenedLap s q) (point (n+2) k) h
  refine ⟨z,(executes_append step _ _ _ _).mpr ⟨act (probe q) s,?_,?_⟩⟩
  · exact (executes_append step _ _ _ _).mpr ⟨_,branchReached a n,_,⟨openHere,rfl⟩,rfl⟩
  · exact (executes_append step _ _ _ _).mpr ⟨screenedLap s q,(lapRuns91 _ _).1.mpr rfl,finalRun⟩

theorem fourLaps (a b : Bool) :
    readAfterCut (armState a 2) 2 2 b =
       (if a then (if b then 4 else 8) else (if b then -8 else -4) : ℤ) := by
  rw [cutArm]
  unfold prepoint
  rw [(branchCount _ _ _).1]
  cases a <;> cases b <;> norm_num [branchIndex,branchSign,ways,Complex.ext_iff,
    Complex.mul_re,Complex.mul_im,Complex.I_sq]

private theorem armCharge (a : Bool) (n : ℕ) :
    charge (armRun a n) = insert (addr false (point 1 (branchIndex a))) keys := by
  rw [armRun,charge_append,charge_append,(runFromKept n).2,(launch 1).2,Finset.union_empty]
  change keys ∪ ({addr false (point 1 (branchIndex a))} ∪ ∅) = _
  simp

theorem selectedRecords (a b : Bool) (n : ℕ) (k : ℤ) :
    charge (bothCuts a b n k) =
      insert (addr false (point 1 (branchIndex a))) (insert (addr false (prepoint n k b))
       (insert (addr true site) (insert (addr false (point (n+2) k)) keys))) := by
  rw [bothCuts,charge_append,charge_append,charge_append,armCharge,(lapRuns91 kept kept).2,Finset.empty_union]
  change (insert _ keys ∪ ({_} ∪ ∅)) ∪ ({_} ∪ ({_} ∪ ∅)) = _
  ext z; simp; tauto

theorem fourLapsPaid (a b : Bool) :
    InClass 5 gTwo source ⟨gTwo,bothCuts a b 2 2⟩ ∧ (charge (bothCuts a b 2 2)).card = 7 := by
  have fee : (charge (bothCuts a b 2 2)).card = 7 := by
    rw [selectedRecords,show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    cases a <;> cases b <;> decide +kernel
  refine ⟨⟨bothCutsLive _ _ _ _ ?_,?_⟩,fee⟩
  · rw [fourLaps]; cases a <;> cases b <;> norm_num
  · change ((charge (bothCuts a b 2 2)).card : NNReal) ≤ 5 + ((1+1 : ℕ) : NNReal)
    rw [fee]; norm_num

theorem fourBeforeProbe (n : ℕ) :
    (∃ t, Executes step (untilFinalProbe n) source t) ∧ (charge (untilFinalProbe n)).card = 4 := by
  constructor
  · exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(launch _).1,_,⟨selectRuns n,rfl⟩,rfl⟩⟩
  · rw [untilFinalProbe,charge_append,(launch _).2]
    change (keys ∪ ({addr true site} ∪ ∅)).card = 4
    rw [Finset.union_empty,Finset.union_comm,Finset.singleton_union,
      Finset.card_insert_of_notMem (fresh _ _)]
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide +kernel

/-- Same capacity for all five trials. Extra headroom never opens the unmarked cancellation. -/
theorem commonBudgetFourLaps :
    (∀ C : NNReal, ¬ InClass C gTwo source ⟨gTwo,test 3 2⟩) ∧
    (∀ a b, InClass 5 gTwo source ⟨gTwo,bothCuts a b 2 2⟩) := by
  constructor
  · intro C h
    have v := (testExecutes 3 2).mp h.1
    exact v (centerCancels 1)
  · exact fun a b => (fourLapsPaid a b).1

theorem flightBook (n : ℕ) : (state n).1.1 = kept.1.1 ∧ (state n).2 = kept.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ih

theorem selectedField (q : V3) (s : Room) :
    (selectedRoom q s).1.2 = onlyAtJ site q (MarkWorld.partOn true (upperRow s q),nil4) := by
  funext p v
  change TwoWaysGrid.madeSecondF q true (TwoWaysGrid.madeFirstF site true s.1.2) p v = _
  by_cases h : p=site <;> by_cases j : v=q <;>
    simp [TwoWaysGrid.madeSecondF,TwoWaysGrid.madeFirstF,TwoWays.gainFirst,TwoWays.gainSecond,
      onlyAtJ,h,j,MarkWorld.partOn,zeroJ,nil4,upperRow]

private theorem selectedFront (q : V3) (s : Room) :
    front (upperRow (selectedRoom q s) q) = front (upperRow s q) := by
  unfold upperRow
  rw [selectedField]
  simp [onlyAtJ,MarkWorld.partOn,front,upperRow]

private theorem partsAgree {v w : Num4} (h : front v = front w) :
    MarkWorld.partOn true v = MarkWorld.partOn true w := by
  have r := congrArg Complex.re h
  have x := congrArg Complex.im h
  simp [front] at r x
  simp [MarkWorld.partOn,r,x]

theorem sameSelectedRoom (q : V3) (s t : Room)
    (book : s.1.1 = t.1.1) (mem : s.2 = t.2) :
    selectedRoom q s = selectedRoom q t ↔ front (upperRow s q) = front (upperRow t q) := by
  constructor
  · intro h
    simpa only [selectedFront] using congrArg (fun z => front (upperRow z q)) h
  · intro h
    apply Prod.ext
    · apply Prod.ext
      · change Function.update (Function.update s.1.1 _ true) _ true =
          Function.update (Function.update t.1.1 _ true) _ true
        rw [book]
      · rw [selectedField,selectedField,partsAgree h]
    · exact mem

private theorem selectedEnd {q : V3} {s z : Room} (e : Executes step (terminalWord q) s z) :
    front (upperRow s q) ≠ 0 ∧ selectedRoom q s = z := by
  obtain ⟨_,⟨_,rfl⟩,_,⟨yes,rfl⟩,rfl⟩ := e
  exact ⟨(probeRuns s q).mp yes,rfl⟩

private theorem suffixRuns {g : Ctx} (p : W) (q : V3) (u : Word Fr gTwo g) {x s : Room}
    (hp : Executes step p x s) :
    (∃ z, Executes step ((p.append (terminalWord q)).append u) x z) ↔
    front (upperRow s q) ≠ 0 ∧ ∃ z, Executes step u (selectedRoom q s) z := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨b,first,tail⟩ := (executes_append step _ _ _ _).mp e
    obtain ⟨a,pre,sel⟩ := (executes_append step _ _ _ _).mp first
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ hp)
    subst a
    obtain ⟨nz,rfl⟩ := selectedEnd sel
    exact ⟨nz,z,tail⟩
  · rintro ⟨nz,z,tail⟩
    obtain ⟨b,sel⟩ := terminalLive s q nz
    obtain ⟨_,rfl⟩ := selectedEnd sel
    exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,hp,sel⟩,tail⟩⟩

/-- Equal selected amplitudes give the same admission answer to every later
    word, including its entire original bill. The two prefixes may differ. -/
theorem everyPaidSuffix {g : Ctx} (p r : W) (q : V3) (u : Word Fr gTwo g) (C : NNReal)
    {x y s t : Room} (hp : Executes step p x s) (hr : Executes step r y t)
    (bill : charge p = charge r) (book : s.1.1 = t.1.1) (mem : s.2 = t.2)
    (amp : front (upperRow s q) = front (upperRow t q)) :
    InClass C gTwo x ⟨g,(p.append (terminalWord q)).append u⟩ ↔
    InClass C gTwo y ⟨g,(r.append (terminalWord q)).append u⟩ := by
  change (_ ∧ ((charge _).card : NNReal) ≤ cap C gTwo) ↔ (_ ∧ ((charge _).card : NNReal) ≤ cap C gTwo)
  rw [suffixRuns _ _ _ hp,suffixRuns _ _ _ hr,(sameSelectedRoom q s t book mem).mpr amp,amp]
  simp only [charge_append,bill]

/-- Every unmarked lap count inherits the same book, memory and prefix charge. -/
theorem unmarkedPaidSuffix {g : Ctx} (n m : ℕ) (q : V3) (u : Word Fr gTwo g) (C : NNReal)
    (amp : front (upperRow (state n) q) = front (upperRow (state m) q)) :
    InClass C gTwo source ⟨g,((serviceRun n).append (terminalWord q)).append u⟩ ↔
    InClass C gTwo source ⟨g,((serviceRun m).append (terminalWord q)).append u⟩ :=
  everyPaidSuffix _ _ q u C (launch n).1 (launch m).1 ((launch n).2.trans (launch m).2.symm)
    ((flightBook n).1.trans (flightBook m).1.symm) ((flightBook n).2.trans (flightBook m).2.symm) amp

private theorem pulseAtLaunch : armRow false 0 = pulse := by
  funext v
  rw [firstMask]
  change (if v = returnSite then _ else _) = _
  by_cases hv : v = returnSite
  · subst v; rw [if_pos rfl]
    change MarkWorld.partOn true _ = MarkWorld.partOn true (⟨4,0,0,0⟩ : Num4)
    apply partsAgree
    have h := physicalCount 0 0
    calc
      _ = (4 : ℂ) := by simpa [returnSite,imbalance,ways] using h
      _ = _ := by apply Complex.ext <;> norm_num [front]
  · simp [hv,pulse]

theorem localReturn : front (upperRow flying returnSite) = -16 * Complex.I := by
  change front (lap (lap (armRow false 0)) returnSite) = _
  rw [pulseAtLaunch]
  have h : (lap (lap pulse) returnSite).r = 0 ∧ (lap (lap pulse) returnSite).x = -16 := by
    decide +kernel
  apply Complex.ext <;> norm_num [front,h.1,h.2,Complex.mul_re,Complex.mul_im]

private theorem localOpen : front (upperRow flying returnSite) ≠ 0 := by
  rw [localReturn]; norm_num

private theorem stillHere : front (upperRow remade returnSite) = front (upperRow flying returnSite) := by
  unfold remade
  rw [maskAt,if_pos rfl]; rfl

private theorem historiesReach :
    Executes step flyingWord source flying ∧ Executes step remadeWord source remade ∧
      charge flyingWord = charge remadeWord := by
  have a := branchReached false 2
  refine ⟨a,(executes_append step _ _ _ _).mpr ⟨_,a,_,⟨?_,rfl⟩,rfl⟩,?_⟩
  · exact ⟨site,Or.inl ((visible _).mpr localOpen)⟩
  · rw [remadeWord,charge_append,flyingWord,armCharge]
    change insert (addr false returnSite) keys = insert (addr false returnSite) keys ∪
      ({addr false returnSite} ∪ ∅)
    simp

private theorem sameBook : flying.1.1 = remade.1.1 := by
  change Function.update (state 1).1.1 (TiedGrid.wayRec false (0,0) returnSite true) true =
    Function.update (Function.update (state 1).1.1 (TiedGrid.wayRec false (0,0) returnSite true) true)
      (TiedGrid.wayRec false (0,0) returnSite true) true
  simp

theorem genuineLoss {g : Ctx} (u : Word Fr gTwo g) (C : NNReal) :
    selectedRoom returnSite flying = selectedRoom returnSite remade ∧
    (InClass C gTwo source ⟨g,(flyingWord.append (terminalWord returnSite)).append u⟩ ↔
     InClass C gTwo source ⟨g,(remadeWord.append (terminalWord returnSite)).append u⟩) := by
  exact ⟨(sameSelectedRoom _ _ _ sameBook rfl).mpr stillHere.symm,
    everyPaidSuffix _ _ _ _ _ historiesReach.1 historiesReach.2.1 historiesReach.2.2
      sameBook rfl stillHere.symm⟩

private theorem visibleElsewhere : front (upperRow flying (point 3 0)) ≠ 0 := by
  change front (armRow false 2 (point (2+1) 0)) ≠ 0
  rw [(branchCount false 2 0).1]; norm_num [ways,branchIndex,branchSign]

private theorem absentElsewhere : front (upperRow remade (point 3 0)) = 0 := by
  have h : point 3 0 ≠ returnSite := by decide +kernel
  unfold remade
  rw [maskAt,if_neg h,frontNil]

private theorem paidAt (w : W) (s : Room) (q : V3) (hw : Executes step w source s)
    (live : front (upperRow s q) ≠ 0) :
    ∃ e, Executes step (w.append (terminalWord q)) source e := by
  obtain ⟨e,he⟩ := terminalLive s q live
  exact ⟨e,(executes_append step _ _ _ _).mpr ⟨_,hw,he⟩⟩

theorem bothFinishAtFive :
    InClass 3 gTwo source ⟨gTwo,flyingWord.append (terminalWord returnSite)⟩ ∧
    InClass 3 gTwo source ⟨gTwo,remadeWord.append (terminalWord returnSite)⟩ ∧
    (charge (flyingWord.append (terminalWord returnSite))).card = 5 ∧
    (charge (remadeWord.append (terminalWord returnSite))).card = 5 := by
  have fee : (charge (flyingWord.append (terminalWord returnSite))).card = 5 := by
    rw [charge_append,flyingWord,armCharge]
    change (insert (addr false returnSite) keys ∪
      ({addr true site} ∪ ({addr false returnSite} ∪ ∅))).card = 5
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide +kernel
  have eq : charge (remadeWord.append (terminalWord returnSite)) =
      charge (flyingWord.append (terminalWord returnSite)) := by
    rw [charge_append,charge_append,← historiesReach.2.2]
  refine ⟨⟨paidAt _ _ _ historiesReach.1 localOpen,?_⟩,
    ⟨paidAt _ _ _ historiesReach.2.1 (stillHere.trans_ne localOpen),?_⟩,fee,?_⟩
  · change ((charge _).card : NNReal) ≤ 3 + ((1+1 : ℕ) : NNReal)
    rw [fee]; norm_num
  · change ((charge _).card : NNReal) ≤ 3 + ((1+1 : ℕ) : NNReal)
    rw [eq,fee]; norm_num
  · rw [eq,fee]

theorem earlierSeparator :
    InClass 4 gTwo source ⟨gTwo,flyingWord.append (terminalWord (point 3 0))⟩ ∧
    (∀ C, ¬ InClass C gTwo source ⟨gTwo,remadeWord.append (terminalWord (point 3 0))⟩) := by
  refine ⟨⟨paidAt _ _ _ historiesReach.1 visibleElsewhere,?_⟩,?_⟩
  · have fee : (charge (flyingWord.append (terminalWord (point 3 0)))).card = 6 := by
      rw [charge_append,flyingWord,armCharge]
      change (insert (addr false returnSite) keys ∪
        ({addr true site} ∪ ({addr false (point 3 0)} ∪ ∅))).card = 6
      rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
      decide +kernel
    change ((charge _).card : NNReal) ≤ 4 + ((1+1 : ℕ) : NNReal)
    rw [fee]; norm_num
  · rintro C ⟨⟨z,h⟩,_⟩
    obtain ⟨a,pre,sel⟩ := (executes_append step _ _ _ _).mp h
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans
      (Seeker.Pair083.reached83 _ historiesReach.2.1)
    subst a
    exact (selectedEnd sel).1 absentElsewhere

/-- Every nonnegative net count is realized from the same original launch.
    All successful terminal words use five addresses, independent of that count. -/
theorem realizesEveryCount (r : ℕ) :
    front (upperRow (state ((r+1)+1)) (point ((r+1)+1) 1)) = 4 * Complex.I * (r : ℂ) ∧
    (InClass 3 gTwo source ⟨gTwo,test (r+1) 1⟩ ↔ r ≠ 0) ∧
    (charge (test (r+1) 1)).card = 5 := by
  refine ⟨?_,?_,five _ _⟩
  · change front (((state ((r+1)+1)).1.2 site (point ((r+1)+1) 1)).1) = _
    rw [unitsAtOneBackward,Nat.cast_succ]; ring
  · simp [paidTest,oneBackward]

end

end Astra.EmissionMultiplicity
