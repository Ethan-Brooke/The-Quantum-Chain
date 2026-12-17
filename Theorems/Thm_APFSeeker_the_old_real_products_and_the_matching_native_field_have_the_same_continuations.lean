/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_old_real_products_and_the_matching_native_field_have_the_same_continuations
title: The old real inlet and the reached held product can differ in size with every original continuation preserved
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The old real inlet and the reached held product can differ in size with every original continuation preserved. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_sweep_matches_a_rank_one_input_for_every_starting_memory_without_consulting_the_writer
import Theorems.Thm_APFSeeker_the_inlet_remembers_each_amplitude_and_the_product_test_is_preserved_by_the_common_turn

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

theorem scalarBack (n : ℤ × ℤ) (a : Fin 3) (F : JField) :
    backRow a (field n F) = field n (backRow a F) := by
  funext p q
  simp [backRow,field,joint,num,TwoWays.cmul,back,Num4.ext_iff]
  ring_nf
  simp

theorem scalarInlet (n : ℤ × ℤ) (p : Joint2) : inlet (joint n p) = field n (inlet p) := by
  unfold inlet packet
  rw [CornerScalar.localized,scalarBack,scalarBack,scalarBack]

theorem findRow (i : Bool) (y : D) :
    ∃ x : D, ∃ n : ℤ × ℤ, (n = (0,2) ∨ n = (0,-2)) ∧
      pairRead x y = joint n (factors i i) := by
  have h : ∀ (b : Bool) (d : D), ∃ a : D,
      pairRead a d = joint (0,2) (factors b b) ∨
      pairRead a d = joint (0,-2) (factors b b) := by decide +kernel
  obtain ⟨x,e|e⟩ := h i y
  · exact ⟨x,(0,2),Or.inl rfl,e⟩
  · exact ⟨x,(0,-2),Or.inr rfl,e⟩

theorem atCut (s : Room) (p q : Joint2) (n : ℤ × ℤ)
    (a : s.1.2 = inlet p) (b : q = joint n p) (k : n ≠ (0,0)) :
    ∀ C, Return.cls C s = Return.cls C ((s.1.1,inlet q),s.2) := by
  intro C
  have e : ((s.1.1,inlet q),s.2) = CornerScalar.state n s := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change inlet q = field n s.1.2
    rw [a,b,scalarInlet]
  rw [e]
  exact (CornerScalar.physical C n k s).symm

theorem rowWitness (i : Bool) (m : Memory) :
    let s := source m (factors i i)
    ∃ (t : Room) (a b : W) (u z : Room), Executes step walk s t ∧ t.1 = s.1 ∧ walk = a.append (twiceHere.append b) ∧
      Executes step a s u ∧ stable u ∧ Executes step twiceHere u z ∧ stable z ∧
      u.1 = z.1 ∧ z.1 = s.1 ∧ Executes step b z t ∧
      ∃ n : ℤ × ℤ, (n = (0,2) ∨ n = (0,-2)) ∧
      pairOf (native u.2) (native z.2) = joint n (factors i i) := by
  intro s
  obtain ⟨_,t,e,k,_,_,v⟩ := walkRun s
  let r := Return.settled s
  obtain ⟨x,n,d,g⟩ := findRow i (view r).2.1
  let point : View := (x,(view r).2)
  have reach : menu (view r) point := ⟨point,slideReach _ _ x _,Or.inl rfl⟩
  obtain ⟨a,b,u,z,o,h,j,w,l,f,stableZ,y,last⟩ := v point reach
  have blank : t.1.1 = s.1.1 := congrArg Prod.fst k
  have lo : z.1.1 = s.1.1 := by
    funext c
    by_contra diff
    have pos : z.1.1 c = true := by
      change z.1.1 c ≠ false at diff
      simpa using diff
    have on := (First224.bookLaw b last c).mpr (.inl pos)
    rw [blank] at on
    exact Bool.false_ne_true on
  have grid : u.1.2 = s.1.2 := by
    have E : r.1 = s.1 := (Return.pairRun Return.order _).2.2.1
    exact (congrArg (fun z : View => z.2.2) w).trans (congrArg Prod.snd E)
  exact ⟨t,a,b,u,z,e,k,o,h,j,l,stableZ,f.symm,Prod.ext lo ((congrArg Prod.snd f).trans grid),
    last,n,d,y.trans g⟩

end Seeker.Past245
