/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_repeated_original_services_retain_each_interior_cell_and_the_same_three_keys
title: Repeated service retains the original interior and costs exactly three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 325, item five. Paper 1 Supplement v9.28, original occupancy and complete resource account. Seeker 098 in the original two-ring world.
statement: For any finite positive number of native services the eighteen off-list records persist, and cell four distinguishes the specified equal-class companions at the original whole price.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_store_preserves_all_eighteen_original_interior_readings_at_service
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFPaper6.TwoWays (singlet cmul)
open APFPaper6.TwoWaysGrid (onlyAtJ JField gainPair zeroJ)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open APFOne.LoadedInlet (fly)
open APFOne.CornerScalar (joint field)
open Seeker.Derivation (sameWord flatFinish zeroGain)
open Seeker.Lineage092 (normal92 filterInput92)
open Seeker.Dispatch (Room keys)
open Seeker.Service097 (priced97 off97)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)
open LawsOfForm (value)
namespace Seeker.Repeat098

theorem neverZero98 (n : ℕ) : gain98 n ≠ (0,0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro hz
    have hi : 4*(gain98 n).2 = 0 := congrArg Prod.fst hz
    have hr : -4*(gain98 n).1 = 0 := congrArg Prod.snd hz
    exact ih (Prod.ext (by omega) (by omega))

private theorem unitHome : gainPair false (fly (fly seed98) site site) = joint zeroGain singlet := by
  decide +kernel

theorem transfer98 (z : ℤ × ℤ) :
    gainPair false (fly (fly (field z seed98)) site site) = joint (stepGain325 z) singlet := by
  have transport (G : JField) : fly (field z G) = field z (fly G) := by
    simp only [fly,(CornerScalar.tick z _ _).2]
  rw [transport, transport]
  change gainPair false (joint z (fly (fly seed98) site site)) = _
  rw [CornerScalar.project,unitHome]
  obtain ⟨r,i⟩ := z
  apply Prod.ext <;> apply TurnRule3.Num4.ext <;>
    simp [stepGain325,zeroGain,singlet,joint,CornerScalar.num,cmul] <;> ring

theorem field98 (n : ℕ) (m : Memory) : (end98 n m).1.2 = field (gain98 n) seed98 := by
  cases n with
  | zero => rfl
  | succ n => exact CornerScalar.localized _ _ _ _

theorem offList98 (n : ℕ) (m : Memory) (j : Fin 18) : (end98 n m).2.2 j = m.2 j := by
  induction n with
  | zero => exact off97 m j
  | succ n ih =>
    exact (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell APFMark.Inside.twoModulators.dims
      (end98 n m).2 j).trans ih

theorem nextService98 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (n : ℕ) (m : Memory) :
    Executes step sameWord.val.2 (end98 n m) (end98 (n+1) m) ∧
    InClass C gTwo (end98 n m) sameWord.val ∧ satisfies C hr (end98 (n+1) m) := by
  let x := end98 n m
  let cut := Seeker.Lineage091.atSix91 x
  let z := gain98 (n+1)
  have arrival : filterInput92 x = joint z singlet := by
    change gainPair false (fly (fly (end98 n m).1.2) site site) = _
    rw [field98,transfer98]
    rfl
  have nonzero : joint z singlet ≠ zeroJ := by
    intro eq
    have both := congrArg (fun v : TwoWays.Joint2 => (v.1.y,v.1.z)) eq
    exact neverZero98 (n+1) (by simpa [singlet,joint,CornerScalar.num,cmul,zeroJ] using both)
  have guard : gainPair false (cut.1.2 site site) ≠ zeroJ := by
    change filterInput92 x ≠ zeroJ
    rwa [arrival]
  have service := (FullLinkedService.service_iff C hc hr cut).2 guard
  have keepKey : (act (writer site) cut).1.1 (pairKey site) = true := by
    change Function.update cut.1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have keep := (ServingMotion.executes_iff site (act (writer site) cut) _).2 ⟨keepKey,rfl⟩
  have flyRun := (Seeker.Lineage091.sixRuns91 x cut).1.mpr rfl
  have reached : Executes step sameWord.val.2 x (ServingMotion.finish (act (writer site) cut)) :=
    (executes_append step Seeker.Coupling.motion (writeServe site) _ _).2
      ⟨_,flyRun,_,service.2.1,keep⟩
  have endpoint : ServingMotion.finish (act (writer site) cut) = end98 (n+1) m := by
    change normal92 x (filterInput92 x) = normal92 x (joint z singlet)
    rw [arrival]
  refine ⟨endpoint ▸ reached,⟨⟨_,reached⟩,?_⟩,endpoint ▸ service.2.2.2.2.2.1⟩
  change calibration gTwo (charge sameWord.val.2) ≤ cap C gTwo
  rw [show charge sameWord.val.2 = keys from Seeker.Coupling.cost.2.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem resource98 (n : ℕ) : charge (repeatWord98 n) = keys := by
  induction n with
  | zero => exact Seeker.Coupling.cost.2.1
  | succ n ih =>
    change charge ((repeatWord98 n).append sameWord.val.2) = keys
    rw [charge_append,ih,show charge sameWord.val.2 = keys from Seeker.Coupling.cost.2.1, Finset.union_self]

theorem allServices98 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory) (n : ℕ) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step (repeatWord98 n) (start site b m) (end98 n m) ∧
    InClass C gTwo (start site b m) ⟨gTwo,repeatWord98 n⟩ ∧ satisfies C hr (end98 n m) ∧
    charge (repeatWord98 n) = keys ∧ ∀ ε, bill86 ε (repeatWord98 n) = 3*ε := by
  obtain ⟨_,owner,_,member,_,_,_,_,run,_,met⟩ := Seeker.Pair083.occupied83 C hc hr b m
  have iterate (k : ℕ) : Executes step (repeatWord98 k) (start site b m) (end98 k m) ∧ satisfies C hr (end98 k m) := by
    induction k with
    | zero => exact ⟨run,met⟩
    | succ k ih =>
      obtain ⟨tail,_,full⟩ := nextService98 C hc hr k m
      exact ⟨(executes_append step _ _ _ _).2 ⟨_,ih.1,tail⟩,full⟩
  obtain ⟨reached,full⟩ := iterate n
  refine ⟨owner,member,reached,⟨⟨_,reached⟩,?_⟩,full,resource98 n,priced97 _ (resource98 n)⟩
  change calibration gTwo (charge (repeatWord98 n)) ≤ cap C gTwo
  rw [resource98]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem nextReading98 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory)
    (n : ℕ) (j : Fin 18) :
    let w := (repeatWord98 n).append (cellTest90 j)
    (InClass C gTwo (start site b m) ⟨gTwo,w⟩ ↔ value (m.2 j) = true) ∧
    charge w = keys ∧ ∀ ε, bill86 ε w = 3*ε := by
  intro w
  obtain ⟨_,_,reached,_,_,price,_⟩ := allServices98 C hc hr b m n
  have total : charge w = keys := by
    change charge ((repeatWord98 n).append (cellTest90 j)) = keys
    rw [charge_append,price,Finset.union_eq_left.mpr (cellTestKeys90 j)]
  have budget := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  refine ⟨?_,total,priced97 _ total⟩
  have tail := cellTestRuns90 C (end98 n m) j
  rw [offList98] at tail
  constructor
  · rintro ⟨⟨z,go⟩,_⟩
    obtain ⟨t,pre,test⟩ := (executes_append step _ _ _ _).1 go
    have unique := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ reached)
    subst t
    exact tail.mp ⟨⟨z,test⟩,le_trans (Nat.cast_le.mpr (Finset.card_le_card (cellTestKeys90 j))) budget⟩
  · intro bit
    obtain ⟨⟨z,test⟩,_⟩ := tail.mpr bit
    exact ⟨⟨z,(executes_append step _ _ _ _).2 ⟨_,reached,test⟩⟩,by
      change calibration gTwo (charge w) ≤ cap C gTwo
      rwa [total]⟩

theorem companionAfter98 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) (x y : D) :
    Seeker.Original097.joint97 x y = Seeker.Original097.joint97 (rev x) y ∧
    let w := (repeatWord98 n).append (cellTest90 4)
    (InClass C gTwo (start site b (canonical97 x y)) ⟨gTwo,w⟩ ↔
      ¬ InClass C gTwo (start site b (canonical97 (rev x) y)) ⟨gTwo,w⟩) ∧
    charge w = keys ∧ ∀ ε, bill86 ε w = 3*ε := by
  have a := nextReading98 C hc hr b (canonical97 x y) n 4
  have c := nextReading98 C hc hr b (canonical97 (rev x) y) n 4
  refine ⟨(Seeker.Original097.boundary97 ..).2.mp (Seeker.Original097.companionsAtReceiver97 x y).2.1,?_,a.2⟩
  rw [a.1,c.1]
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> first
    | exact (by decide : false = true ↔ ¬true = true)
    | exact (by decide : true = true ↔ ¬false = true)

theorem checkedTask98 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory)
    (n : ℕ) (j : Fin 18) (yes : value (m.2 j) = true) :
    ∃ z, Executes step ((repeatWord98 n).append (cellTest90 j)) (start site b m) z ∧
      satisfies C hr z := by
  obtain ⟨_,_,run,_,met,_⟩ := allServices98 C hc hr b m n
  obtain ⟨⟨z,exec⟩,_⟩ := (nextReading98 C hc hr b m n j).1.mpr yes
  obtain ⟨t,pre,post⟩ := (executes_append step _ _ _ _).1 exec
  have unique := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ run)
  subst t
  have listed (i : Fin (APFMark.Inside.twoModulators.dims.1+1)) : value ((end98 n m).2.1 i) = true := by
    have finished (x : Room) : value ((ServingMotion.finish x).2.1 i) = true := by
      change value (APFMark.Inside.drawCell APFMark.Inside.twoModulators.dims x.2
        (.beside (LawsOfForm.embed (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ i))
        (.var i.val))) = true
      rw [show APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ i = LawsOfForm.marked by
        simp [APFMark.Inside.marksAt, APFMark.Listed.marksAt]]
      rfl
    cases n <;> exact finished _
  have agree : ReturnTest.agrees z (end98 n m) := by
    obtain ⟨v,⟨_,wire⟩,w,⟨guard,read⟩,last⟩ := post
    change w = z at last
    subst z; subst w; subst v
    exact ⟨rfl,fun i => guard.trans (listed i).symm,fun k => congrArg value
      (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell APFMark.Inside.twoModulators.dims (end98 n m).2 k)⟩
  have eq : Seeker.Return.cls C z = Seeker.Return.cls C (end98 n m) :=
    Quot.sound (ReturnTest.agree_gives_same_profile C _ _ agree)
  refine ⟨z,exec,?_⟩
  intro q hq
  rw [eq]
  exact met q hq

/-- A single native store from arbitrary mark memory, followed without intervening
operations by a positive number of unchanged services and a chosen interior test. -/
theorem storedRepeat (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (initial : Memory) (v : Seeker.Memory098.Interior98) (n : ℕ) (j : Fin 18) :
    let m := Seeker.Memory098.memory98 v
    let put := Seeker.Memory098.store98 v
    let w := put.append (repeatWord98 n)
    let s := start site b initial
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step w s (end98 n m) ∧ InClass C gTwo s ⟨gTwo,w⟩ ∧
    satisfies C hr (end98 n m) ∧ (end98 n m).2.2 = v ∧
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    charge (w.append (cellTest90 j)) = keys ∧ (∀ ε, bill86 ε (w.append (cellTest90 j)) = 3*ε) ∧
    (InClass C gTwo s ⟨gTwo,w.append (cellTest90 j)⟩ ↔ value (v j) = true) ∧
    (value (v j) = true → ∃ z, Executes step (w.append (cellTest90 j)) s z ∧ satisfies C hr z) := by
  intro m put w s
  obtain ⟨draw,cost⟩ := Seeker.Memory098.writes98 v s
  obtain ⟨occ,member,serve,_,task,paid,_⟩ := allServices98 C hc hr b m n
  have run := (executes_append step put (repeatWord98 n) s _).2 ⟨_,draw,serve⟩
  have whole : charge w = keys := (charge_append _ _).trans (by rw [paid,Finset.union_eq_right.mpr cost])
  have check : charge (w.append (cellTest90 j)) = keys := (charge_append _ _).trans
    (by rw [whole,Finset.union_eq_left.mpr (cellTestKeys90 j)])
  have capKeys := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  have fits : calibration gTwo (charge w) ≤ cap C gTwo := whole ▸ capKeys
  have fitsTest : calibration gTwo (charge (w.append (cellTest90 j))) ≤ cap C gTwo := check ▸ capKeys
  have probe (bit : value (v j) = true) : ∃ z, Executes step (w.append (cellTest90 j)) s z ∧ satisfies C hr z := by
    obtain ⟨z,test,met⟩ := checkedTask98 C hc hr b m n j bit
    obtain ⟨u,pre,tail⟩ := (executes_append step _ _ _ _).1 test
    exact ⟨z,(executes_append step _ _ _ _).2 ⟨u,(executes_append step _ _ _ _).2 ⟨_,draw,pre⟩,tail⟩,met⟩
  refine ⟨occ,member,run,⟨⟨_,run⟩,fits⟩,task,funext (offList98 n m),whole,priced97 _ whole,check,priced97 _ check,⟨?_,?_⟩,probe⟩
  · rintro ⟨⟨z,all⟩,_⟩
    obtain ⟨y,pr,tail⟩ := (executes_append step _ _ _ _).1 all
    have unique := (Seeker.Pair083.reached83 _ pr).symm.trans (Seeker.Pair083.reached83 _ run)
    subst y
    have bit := (cellTestRuns90 C (end98 n m) j).1 ⟨⟨z,tail⟩,
      le_trans (Nat.cast_le.mpr (Finset.card_le_card (cellTestKeys90 j))) capKeys⟩
    rw [offList98] at bit
    change value ((Seeker.Memory098.memory98 v).2 j) = true
    exact bit
  · intro bit
    obtain ⟨z,yes,_⟩ := probe bit
    exact ⟨⟨z,yes⟩,fitsTest⟩

end Seeker.Repeat098
