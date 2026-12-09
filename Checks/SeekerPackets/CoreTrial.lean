import CoreCycle
set_option autoImplicit false
namespace Seeker.Core
open Seeker.RingTest APFPaper5.K1.SideAndRing APFClosedWorld.Occupant APFOne.FamilyOnTheRing

def cadence (t : Nat) := decide (t % 2 = 0)
def pairAt (x : D) (n : Nat) :=
  Q.recordProfile x cadence (2*n+1) false ∧ Q.recordProfile x cadence (2*n+3) false

theorem atPair (x : D) (n : Nat) :
    pairAt x n ↔ Q.run cadence x (2*n) = a := by
  have h0 : cadence (2*n) = true := by simp [cadence]
  have h1 : cadence (2*n+1) = false := by simp [cadence,Nat.add_mod]
  have h2 : cadence (2*n+2) = true := by simp [cadence]
  have h3 : cadence (2*n+3) = false := by simp [cadence,Nat.add_mod]
  unfold pairAt
  rw [atRest,atRest,h1,h3]
  unfold Place.outAt
  rw [show Q.run cadence x (2*n+3) = J (J (Q.run cadence x (2*n))) by
        rw [Place.run,Place.run,Place.run,h2,h1,h0]; rfl,
      show Q.run cadence x (2*n+1) = J (Q.run cadence x (2*n)) by
        rw [Place.run,h0]; rfl]
  generalize Q.run cadence x (2*n) = u
  obtain ⟨i,j⟩ := u
  cases i <;> cases j <;> decide

theorem actualAt (z : St) (n : Nat) :
    physical cadence z (2*n) = knock^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,physical,physical,ih,Function.iterate_succ_apply']
    simp [cadence,Nat.add_mod]

theorem oneTrial (z : St) (h : held z) (n : Nat) :
    sustained (knock^[n] z) ↔ pairAt (readD z) n := by
  rw [← actualAt,← normal z h]
  generalize readD z = x
  rw [tracks,heldWindow,(stateFacts _).2.1,atPair]

def side (i : Bool) (c : Ctx2) := if i then c.2 else c.1
def seen (L : Family) (i : Bool) (n : Nat) :=
  ∃ c ∈ L, pairAt (readD (side i c)) n
theorem windows (L : Family) (h : ∀ c ∈ L, held c.1 ∧ held c.2) (i : Bool) (n : Nat) :
    (∃ c ∈ turn^[n] L, sustained (side i c)) ↔ seen L i n := by
  have eq (m : Nat) : turn^[m] L = L.map (advance^[m]) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [turn, List.map_map, Function.iterate_succ']
  have ax (c : Ctx2) (m : Nat) : side i (advance^[m] c) = knock^[m] (side i c) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      cases i <;> rfl
  have armHeld (c : Ctx2) (hc : c ∈ L) : held (side i c) := by
    cases i
    · exact (h c hc).1
    · exact (h c hc).2
  rw [eq]
  constructor
  · rintro ⟨d,hd,k⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    rw [ax,oneTrial _ (armHeld c hc)] at k
    exact ⟨c,hc,k⟩
  · rintro ⟨c,hc,k⟩
    refine ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
    rw [ax,oneTrial _ (armHeld c hc)]
    exact k

def matchAt (L : Family) (n : Nat) :=
  seen L true n ∧ seen L true (n+1) ∧ seen L false (n+1)
def readRun (L : Family) := matchAt L 0 ∨ matchAt L 1 ∨ matchAt L 2 ∨ matchAt L 3

theorem fixedTrial (L : Family) (h : ∀ c ∈ L, held c.1 ∧ held c.2) :
    readRun L ↔ cycle L := by
  have e (n : Nat) : matchAt L n ↔ aligned (turn^[n] L) := by
    unfold matchAt
    rw [← windows L h true n, ← windows L h true (n+1), ← windows L h false (n+1),
      Function.iterate_succ_apply']
    rfl
  unfold readRun
  rw [e,e,e,e]
  rfl

theorem trialSplit : readRun F ∧ ¬ readRun G := by
  rw [fixedTrial F (fun c h => ⟨(inputsReady.1 c h).1,(inputsReady.1 c h).2.1⟩),
      fixedTrial G (fun c h => ⟨(inputsReady.2 c h).1,(inputsReady.2 c h).2.1⟩)]
  exact relativeSplit

end Seeker.Core