/-
APF Foundation Ledger — private research, Seeker 194
name: APFSeeker_the_eight_reached_frames_have_different_paid_futures_on_the_same_grid
title: The eight frames at the same grid have distinct paid futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's Undoing.frame and relayBack, the original numOfTwo sign reading, Seeker 132 and 193. Original receiver only. No spatial field installation or inverse for a making.
status: Proved for the stated private research scope.
statement: The original gate tests separate the eight cuts even after the entire prefix is charged. The eighth application restores the original continuation class.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_pair_performs_the_reverse_endpoint_operation_and_two_mirrors
import Theorems.Thm_APFSeeker_a_square_root_of_the_common_knock_needs_eight_different_readings

set_option autoImplicit false

namespace Seeker.Frame194

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (frame relayBack)
open APFSib.Links (iTurn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Revive192 (previous back)
open Seeker.Reflection193 (flipRoom flipWord)
open Seeker.Cells151 (residual)

open Seeker.Return (cls)
open Seeker.Cells151 (readCell)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem testSign (h : served C hr b w s a) (k : Fin 2) (i : Fin 8) :
    let v := w.append (readCell (.inr (Timed150.j k i)))
    let yes := eight (if k = 0 then a.1 else a.2) i = true
    (InClass C gTwo (launch b) ⟨gTwo,v⟩ ↔ yes) ∧
    (yes → Complete C hr b v s) ∧ charge v = keys := by
  have e : context89 s.2 k = (input (if k = 0 then a.1 else a.2),
      eight (if k = 0 then a.1 else a.2)) := by
    fin_cases k
    · exact h.2.2.1
    · exact h.2.2.2
  have bit : Cells151.bit s (.inr (Timed150.j k i)) =
      eight (if k = 0 then a.1 else a.2) i :=
    (Timed150.rawGate k i s).trans (congrFun (congrArg Prod.snd e) i)
  have u := Cells151.completeRead C hr b w s h.1 (.inr (Timed150.j k i))
  rw [bit] at u
  exact u

theorem recover {v : LocalWord} {t : Room} {d : Pair} (h : served C hr b w s a)
    (u : served C hr b v t d) (e : residual C s = residual C t) : a = d := by
  have fit := h.1.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at fit
  rw [h.1.2.2.2.1] at fit
  have all := (Cells151.allValues C s t fit e).2
  have g : reading s = reading t :=
    Num4.ext (congrArg signZ (all 4)) (congrArg signZ (all 8))
      (congrArg signZ (all 13)) (congrArg signZ (all 17))
  exact vectorFaithful ((readAt s a h.2.2).symm.trans (g.trans (readAt t d u.2.2)))

theorem paidEight (h : served C hr b w s a) :
    Function.Injective (fun i : Fin 8 => residual C (mirror^[i.val] s)) := by
  intro i j e
  apply eightDistinct a
  exact recover (frameRun h i.val).1 (frameRun h j.val).1 e

theorem profileEight (h : served C hr b w s a) :
    Function.Injective (fun i : Fin 8 => cls C (mirror^[i.val] s)) := by
  intro i j e
  exact paidEight h (Profile186.toSpent C _ _ e)

theorem backAtEight (h : served C hr b w s a) :
    joined C hr b (runFrame w 8) w (mirror^[8] s) s := by
  obtain ⟨d,g,_⟩ := frameRun h 8
  have e : spin^[8] a = a := eightReturn a
  rw [e] at d
  exact coincide d h g

theorem noGrid (h : served C hr b w s a) :
    ¬ ∃ f : _ → WordFrom Fr gTwo → Prop,
      ∀ i : Fin 8, f (mirror^[i.val] s).1 = residual C (mirror^[i.val] s) := by
  rintro ⟨f,e⟩
  have d : (0 : Fin 8) = 1 := by
    apply paidEight h
    change residual C (mirror^[(0 : Fin 8).val] s) = residual C (mirror^[(1 : Fin 8).val] s)
    rw [← e 0,← e 1]
    rfl
  exact (by decide : (0 : Fin 8) ≠ 1) d

/-- A single fixed original test suffices given deterministic stepping and return of the code
on equal paid futures. The alphabet counts labels of the combined memory, not its cells. -/
theorem singleTestBound (h : served C hr b w s a) {X : Type*} [Fintype X]
    (code : Room → X) (next : X → X) (yes : X → Prop)
    (respects : ∀ x y, residual C x = residual C y → code x = code y)
    (tracks : ∀ n : ℕ, code (mirror^[n+1] s) = next (code (mirror^[n] s)))
    (predict : ∀ n : ℕ, yes (code (mirror^[n] s)) ↔ InClass C gTwo (launch b)
      ⟨gTwo,(runFrame w n).append (readCell (.inr (Timed150.j 0 3)))⟩) :
    8 ≤ Fintype.card X := by
  have follow (n : ℕ) : code (mirror^[n] s) = next^[n] (code s) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tracks,ih,Function.iterate_succ_apply']
  have all : next^[8] (code s) = code s := by
    rw [← follow]
    exact respects _ _ (backAtEight h).2.2.2.1
  have read (n : ℕ) : yes (code (mirror^[n] s)) ↔ eight (spin^[n] a).1 3 = true :=
    (predict n).trans (testSign (frameRun h n).1 0 3).1
  have half : next^[4] (code s) ≠ code s := by
    rw [← follow]
    intro eq
    have init : yes (code s) ↔ eight a.1 3 = true := read 0
    have other := read 4
    rw [eq] at other
    have changed : ∀ p : Fin 4, ¬ (eight p 3 = true ↔ eight (p+2) 3 = true) := by
      decide +kernel
    have add : (spin^[4] a).1 = a.1 + 2 :=
      (show ∀ x : Pair, (spin^[4] x).1 = x.1 + 2 by decide +kernel) a
    rw [add] at other
    exact changed _ (init.symm.trans other)
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (eightFromHalf next (code s) all half)

/-- Four successive answers at the same first sign recover both original held phases. -/
theorem firstRecovers (a d : Pair)
    (e : ∀ n : ℕ, n < 4 → eight (spin^[n] a).1 3 = eight (spin^[n] d).1 3) : a = d := by
  have check : ∀ p q : Fin 4, eight p 3 = eight q 3 →
      eight (p+1) 3 = eight (q+1) 3 → p = q := by decide +kernel
  exact Prod.ext (check _ _ (e 0 (by decide)) (e 2 (by decide)))
    (check _ _ (e 1 (by decide)) (e 3 (by decide)))

/-- No identification of equal paid futures is required here. Even a history-dependent
initialization needs eight distinct labels if the subsequent transition is deterministic. -/
theorem sharpBound (h : served C hr b w s a) {X : Type*} [Fintype X]
    (state : ℕ → X) (next : X → X) (yes : X → Prop)
    (tracks : ∀ n, state (n+1) = next (state n))
    (predict : ∀ n, yes (state n) ↔ InClass C gTwo (launch b)
      ⟨gTwo,(runFrame w n).append (readCell (.inr (Timed150.j 0 3)))⟩) :
    8 ≤ Fintype.card X := by
  have read (n : ℕ) : yes (state n) ↔ eight (spin^[n] a).1 3 = true :=
    (predict n).trans (testSign (frameRun h n).1 0 3).1
  have inj : Function.Injective (fun i : Fin 8 => state i.val) := by
    intro i j eq
    have later (n : ℕ) : state (n+i.val) = state (n+j.val) := by
      induction n with
      | zero => simpa only [Nat.zero_add] using eq
      | succ n ih =>
        rw [Nat.succ_add,Nat.succ_add,tracks,tracks,ih]
    apply eightDistinct a
    apply firstRecovers (spin^[i.val] a) (spin^[j.val] a)
    intro n _
    have same := read (n+i.val)
    rw [later n] at same
    have agree := same.symm.trans (read (n+j.val))
    rw [Function.iterate_add_apply,Function.iterate_add_apply] at agree
    exact Bool.eq_iff_iff.mpr agree
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- The label is the step index modulo eight for this starting pair. -/
theorem fixedCode (h : served C hr b w s a) :
    ∃ yes : Fin 8 → Prop, ∀ n : ℕ, yes (Fin.ofNat 8 n) ↔ InClass C gTwo (launch b)
      ⟨gTwo,(runFrame w n).append (readCell (.inr (Timed150.j 0 3)))⟩ := by
  have wrap (k : Fin 8) : spin (spin^[k.val] a) = spin^[(k+1).val] a := by
    fin_cases k <;> first | rfl | exact eightReturn a
  have add (n : ℕ) : Fin.ofNat 8 (n+1) = Fin.ofNat 8 n + 1 := by
    apply Fin.ext
    change (n+1)%8 = (n%8+1)%8
    exact (Nat.mod_add_mod _ _ _).symm
  have go (n : ℕ) : spin^[n] a = spin^[(Fin.ofNat 8 n).val] a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,add]
      exact wrap _
  refine ⟨fun k => eight (spin^[k.val] a).1 3 = true,?_⟩
  intro n
  have q : InClass C gTwo (launch b)
      ⟨gTwo,(runFrame w n).append (readCell (.inr (Timed150.j 0 3)))⟩ ↔
      eight (spin^[n] a).1 3 = true := (testSign (frameRun h n).1 0 3).1
  rw [go] at q
  exact q.symm

end Seeker.Frame194
