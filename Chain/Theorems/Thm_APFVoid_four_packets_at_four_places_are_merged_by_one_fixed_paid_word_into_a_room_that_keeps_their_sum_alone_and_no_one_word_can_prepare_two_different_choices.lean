/-
name: APFVoid_four_packets_at_four_places_are_merged_by_one_fixed_paid_word_into_a_room_that_keeps_their_sum_alone_and_no_one_word_can_prepare_two_different_choices
title: Four packets at four places are merged by one fixed paid word into a room that keeps their sum alone, and no one word can prepare two different choices
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the four-port merge, Closet void/four-port-merge-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the original grid, with an unscaled reference at home.
 1. independent, deliveredColumn, merged: four packets are set each on its own, and four laps with one mark deliver their sum.
 2. rawIff, deliveries, firstLost: the whole room after it is fixed by the sum and tells it, and no reading of that room gives the first packet.
 3. fees, mergedPaid, allSuffixes, deletePair: the merge costs one unit, and a packet with its reverse can be left out with every paid future the same.
 4. opened, terminal, comparisons, tripleAndOpposite: one fixed question after it, two units in all, tells three like packets from one opposite, and, with a comparison packet set beforehand, tells any two sums apart.
 5. sameGridAfter, sameSuppliedPorts: one word run on two memories over one grid leaves one grid. So a varying choice of packets cannot come from the memory by a fixed word.
note: The bill starts with the packets already there. How they come to be there is not given. Here the sum follows from the relay of the grid, and no rule on families is used. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourPacketsAtFourPlacesOnTheGridTheWordThatMergesThemAndTheQuestionAfterIt
import Theorems.Thm_APFVoid_one_launch_of_096_gives_every_net_count_by_waiting_two_selections_split_it_on_both_sides_and_one_shared_step_makes_two_histories_one
import Definitions.Def_APFVoid_TheLapsAfterTheServiceOf096TheirFieldsTheTerminalWordAndTheTwoSelections

set_option autoImplicit false

noncomputable section

namespace Astra.FourPortMerge

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open APFPaper6.TwoWays (Joint2 gainSecond singlet jadd)

open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madeSecondF)

open APFOne.TicksBeforePair (site)

open APFOne.LoadedInlet (fly)

open APFOne.WriterBoundary (addField)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room)

open Seeker.Lineage091 (lapRuns91 move91 flightWord91)

theorem independent (a b c d : GaussianInt) (i : Fin 4) :
    let F := load (inputs a b c d)
    let v := (F site (port i)).1
    (⟨v.y,v.z⟩ : GaussianInt) = ![a,b,c,d] i ∧ F site site = (Seeker.Coupling.source false) site site := by
  dsimp only
  fin_cases i <;> apply And.intro
  all_goals simp [inputs,load,packet,port,addField,jadd,nadd,CornerScalar.field,CornerScalar.joint,
    CornerScalar.num,TwoWays.cmul,onlyAtJ,singlet,Seeker.Coupling.source,site,zeroJ,V3.ext_iff]

private theorem addTick (k : Fin 3) (F G : JField) :
    tickSecond k (addField F G) = addField (tickSecond k F) (tickSecond k G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [tickSecond,MarkGrid.tickField,MarkWorld.relay,addField,jadd,nadd] <;> abel

private theorem linFlight (n : ℕ) (F G : JField) :
    fly^[n] (addField F G) = addField (fly^[n] F) (fly^[n] G) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih,fly,addTick]

private theorem scaleFlight (n : ℕ) (z : ℤ × ℤ) (F : JField) :
    fly^[n] (CornerScalar.field z F) = CornerScalar.field z (fly^[n] F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih,fly,(CornerScalar.tick z _ _).2]

private theorem columnPlus (n : ℕ) (F G : JField) :
    column n (addField F G) = jadd (column n F) (column n G) := by
  simp [column,linFlight,addField,jadd,nadd,gainSecond,MarkWorld.partOn]

private theorem scaleColumn (n : ℕ) (z : ℤ × ℤ) (F : JField) :
    column n (CornerScalar.field z F) = CornerScalar.joint z (column n F) := by
  simp [column,scaleFlight,CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,
    gainSecond,MarkWorld.partOn]

private theorem portUnit (i : Fin 4) : column 4 (onlyAtJ site (port i) singlet) =
    (⟨0,0,0,0⟩,⟨-4,0,0,0⟩) := by fin_cases i <;> decide +kernel

private theorem referenceUnit : column 4 (Seeker.Coupling.source false) = encode 0 := by decide +kernel

theorem deliveredColumn (L : List Entry) : column 4 (load L) = encode (total L) := by
  induction L with
  | nil => exact referenceUnit
  | cons e L ih =>
    obtain ⟨i,z⟩ := e
    rw [load,columnPlus,ih,packet,scaleColumn,portUnit]
    apply Prod.ext <;> apply Num4.ext <;>
      simp [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,total,encode,jadd,nadd] <;> ring

private theorem supLoad (L : List Entry) : supported (load L) := by
  induction L with
  | nil => intro p h q; simp [load,Seeker.Coupling.source,onlyAtJ,h]
  | cons e L ih =>
    rcases e with ⟨i,z⟩
    intro p h q
    simp [load,addField,packet,CornerScalar.field,CornerScalar.joint,CornerScalar.num,
      TwoWays.cmul,onlyAtJ,h,ih p h q,zeroJ,jadd,nadd]

private theorem supFly {F : JField} (h : supported F) : supported (fly F) := by
  have tick {G : JField} (k : Fin 3) (hg : supported G) : supported (tickSecond k G) := by
    intro p hp q
    simp [tickSecond,MarkGrid.tickField,MarkWorld.relay,hg p hp,zeroJ]
  exact tick 0 (tick 2 (tick 1 h))

private theorem fieldOut (L : List Entry) :
    madeSecondF site true (flown L).1.2 = onlyAtJ site site (encode (total L)) := by
  change madeSecondF site true (fly^[4] (load L)) = _
  have support : supported (fly^[4] (load L)) := supFly (supFly (supFly (supFly (supLoad L))))
  funext p q
  by_cases h : p=site
  · subst p; by_cases k : q=site
    · subst q; simpa only [column,madeSecondF,onlyAtJ,if_true,and_self] using deliveredColumn L
    · simp [madeSecondF,onlyAtJ,k]
  · by_cases k : q = site
    · subst q
      simp only [madeSecondF,onlyAtJ,h,false_and,if_false,support p h site]
      rfl
    · simp [madeSecondF,onlyAtJ,h,k]

private theorem runFlight (n : ℕ) (s : Room) :
    Executes step (Astra.EmissionMultiplicity.run n) s (move91^[n] s) ∧
      charge (Astra.EmissionMultiplicity.run n) = ∅ := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Astra.EmissionMultiplicity.run,Function.iterate_succ_apply']
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,(lapRuns91 _ _).1.mpr rfl⟩,
      by rw [charge_append,ih.2,(lapRuns91 s s).2,Finset.empty_union]⟩

theorem merged (L : List Entry) : Executes step merge (inRoom L) (saved (total L)) := by
  have raw (s : GaussianInt) : (encode s).1.r = 4 := rfl
  have fixed := congrArg (fun j : Joint2 => j.1.r) (deliveredColumn L)
  have openAt : runs takeCol (flown L) := by
    refine ⟨site,Or.inl (Or.inl ?_)⟩
    change ((fly^[4] (load L) site site).1).r ≠ 0
    change ((fly^[4] (load L) site site).1).r = 4 at fixed
    omega
  have out : act takeCol (flown L) = saved (total L) :=
    Prod.ext (Prod.ext rfl (fieldOut L)) rfl
  exact (executes_append step _ _ _ _).mpr ⟨_,(runFlight 4 _).1,_,⟨openAt,rfl⟩,out⟩

theorem rawIff (u v : GaussianInt) : saved u = saved v ↔ u = v := by
  constructor
  · intro eq
    have re := congrArg (fun s : Room => (s.1.2 site site).2.r) eq
    have im := congrArg (fun s : Room => (s.1.2 site site).2.x) eq
    simp [saved,onlyAtJ,encode] at re im
    exact Zsqrtd.ext (by omega) (by omega)
  · rintro rfl; rfl

private theorem atCut {g : Ctx} (L : List Entry) (u : Word Fr gTwo g) :
    (∃ y, Executes step (merge.append u) (inRoom L) y) ↔ ∃ y, Executes step u (saved (total L)) y := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨m,pre,tail⟩ := (executes_append step _ _ _ _).mp h
    exact ⟨y,((Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ (merged L))) ▸ tail⟩
  · rintro ⟨y,h⟩
    exact ⟨y,(executes_append step _ _ _ _).mpr ⟨_,merged L,h⟩⟩

theorem allSuffixes {g : Ctx} (C : NNReal) (L M : List Entry) (u : Word Fr gTwo g)
    (same : total L = total M) :
    InClass C gTwo (inRoom L) ⟨g,merge.append u⟩ ↔ InClass C gTwo (inRoom M) ⟨g,merge.append u⟩ := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [atCut,atCut,same]

theorem fees : (charge merge).card = 1 ∧ (charge checkWord).card = 2 := by
  have fee : charge merge = {inlE gTwo (TiedGrid.wayRec false (0,0) site true)} := by
    rw [merge,charge_append,(runFlight 4 (inRoom [])).2,Finset.empty_union]
    rfl
  constructor
  · rw [fee]; rfl
  · rw [checkWord,charge_append,fee]
    decide +kernel

theorem mergedPaid (C : NNReal) (L : List Entry) :
    InClass C gTwo (inRoom L) ⟨gTwo,merge⟩ ↔ 1 ≤ cap C gTwo := by
  change (_ ∧ ((charge merge).card : NNReal) ≤ _) ↔ _
  rw [fees.1]; simp [show ∃ y, Executes step merge (inRoom L) y from ⟨_,merged L⟩]

theorem opened (s : GaussianInt) : runs checkBack (saved s) ↔ s ≠ -1 := by
  constructor
  · rintro ⟨q,h⟩ rfl
    by_cases eq : q=site <;> simp [TwoWays.firstOpen,saved,onlyAtJ,encode,eq,zeroJ] at h
  · intro non
    refine ⟨site,?_⟩
    change (onlyAtJ site site (encode s) site site).2 ≠ ⟨0,0,0,0⟩
    simp [onlyAtJ,encode,Num4.ext_iff]
    intro re im
    exact non (Zsqrtd.ext (by change s.re = -1; omega) (by change s.im = 0; omega))

theorem terminal (C : NNReal) (L : List Entry) :
    InClass C gTwo (inRoom L) ⟨gTwo,checkWord⟩ ↔ total L ≠ -1 ∧ 2 ≤ cap C gTwo := by
  change (_ ∧ ((charge checkWord).card : NNReal) ≤ _) ↔ _
  rw [fees.2,checkWord,atCut]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,_,⟨h,_⟩,_⟩; exact (opened _).mp h
  · intro h; exact ⟨_,_,⟨(opened _).mpr h,rfl⟩,rfl⟩

/-- Equal totals are exactly equality of the complete rooms reached by this merge. -/
theorem deliveries (L M : List Entry) (x y : Room)
    (hx : Executes step merge (inRoom L) x) (hy : Executes step merge (inRoom M) y) :
    x = y ↔ total L = total M := by
  have identify (N : List Entry) (t : Room) (run : Executes step merge (inRoom N) t) :
      t = saved (total N) :=
    (Seeker.Pair083.reached83 _ run).symm.trans (Seeker.Pair083.reached83 _ (merged N))
  rw [identify L x hx,identify M y hy,rawIff]

@[simp] theorem fourSum (a b c r : GaussianInt) : total (inputs a b c r) = a+b+c+r := by
  simp [inputs,total]; abel

theorem deletePair {g : Ctx} (C : NNReal) (a b z : GaussianInt) (w : Word Fr gTwo g) :
    InClass C gTwo (inRoom (inputs a b z (-z))) ⟨g,merge.append w⟩ ↔
    InClass C gTwo (inRoom (inputs a b 0 0)) ⟨g,merge.append w⟩ := by
  apply allSuffixes; simp

/-- The comparator is supplied at preparation, and is identical in the two trials. -/
theorem comparisons (C : NNReal) (paid : 2 ≤ cap C gTwo) (a b c x y z : GaussianInt) :
    (∀ r : GaussianInt,
      InClass C gTwo (inRoom (inputs a b c r)) ⟨gTwo,checkWord⟩ ↔
      InClass C gTwo (inRoom (inputs x y z r)) ⟨gTwo,checkWord⟩) ↔
      a+b+c = x+y+z := by
  simp only [terminal,fourSum,paid,and_true]
  constructor
  · intro h
    specialize h (-1-(a+b+c))
    by_contra different
    have left : a+b+c + (-1-(a+b+c)) = -1 := by abel
    have right : x+y+z + (-1-(a+b+c)) ≠ -1 := by
      intro bad
      exact different (add_right_cancel (left.trans bad.symm))
    exact (h.mpr right) left
  · intro same r; rw [same]

theorem tripleAndOpposite (C : NNReal) (paid : 2 ≤ cap C gTwo) :
    InClass C gTwo (inRoom (inputs 1 1 1 0)) ⟨gTwo,checkWord⟩ ∧
    ¬ InClass C gTwo (inRoom (inputs (-1) 0 0 0)) ⟨gTwo,checkWord⟩ := by
  simp only [terminal,fourSum,paid,and_true]
  decide +kernel

/-- A fixed executed native word cannot turn two different mark memories on
one and the same grid state into two different prepared grid fields. -/
theorem sameGridAfter {g h : Ctx} (w : Word Fr g h) (x y : St g) (u v : St h)
    (eq : x.1 = y.1) (left : Executes step w x u) (right : Executes step w y v) : u.1 = v.1 := by
  induction w with
  | nil => cases left; cases right; exact eq
  | cons f w ih =>
    rcases left with ⟨_,⟨_,rfl⟩,left⟩
    rcases right with ⟨_,⟨_,rfl⟩,right⟩
    apply ih _ _ _ _ _ left right
    cases f with
    | grid _ op => exact congrArg (TiedGrid.act op) eq
    | marks => exact eq
    | knockBoth => exact congrArg (fun s : TiedGrid.St => (s.1,turnField s.2)) eq

/-- Even with mark guards, if the same preparation word completes on both
held memories over a common grid, it supplied the same packet at each port. -/
theorem sameSuppliedPorts {g : Ctx} (w : Word Fr g gTwo) (x y : St g)
    (a b c d e f h k : GaussianInt) (eq : x.1 = y.1)
    (left : Executes step w x (inRoom (inputs a b c d)))
    (right : Executes step w y (inRoom (inputs e f h k))) (i : Fin 4) :
    ![a,b,c,d] i = ![e,f,h,k] i := by
  let read (s : TiedGrid.St) : GaussianInt :=
    let j := (s.2 site (port i)).1
    ⟨j.y,j.z⟩
  have same := congrArg read (sameGridAfter w _ _ _ _ eq left right)
  exact (independent a b c d i).1.symm.trans (same.trans (independent e f h k i).1)

/-- One cannot decode even the first member's supplied coefficient, uniformly
over the preparation family, from the delivered room. -/
theorem firstLost : ¬ ∃ decoder : Room → GaussianInt, ∀ a b c d : GaussianInt,
    decoder (saved (total (inputs a b c d))) = a := by
  rintro ⟨decoder,correct⟩
  have one := correct 1 0 0 0
  have zero := correct 0 1 0 0
  simp only [fourSum,add_zero,zero_add] at one zero
  exact one_ne_zero (one.symm.trans zero)

end Astra.FourPortMerge
