/-
name: APFVoid_a_paid_receiver_of_three_settings_alike_in_all_three_where_any_opposite_pair_leaves_the_third_and_three_alike_leave_the_opposite_one
title: A paid receiver of three settings, alike in all three, where any opposite pair leaves the third, and three alike leave the opposite one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet 899029b9f, 10370df33 and 6286b42a1, astra/01a27746/join_deletion_235, 22 December 2026; research, carried under record 196, after the
 author's word to the builder of 10:22, "Add voids work". Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the original two banks, from either original launch, at the original three epsilon. A first fixed wire records how the two held signs differ, bit by
 bit. The third setting is given by knocks, and a second fixed wire returns the sign made of all three.
 1. laws: the sign returned does not depend on the order of the three, turns with them, and is the third whenever the other two are opposite. Of three
    alike it is the opposite one.
 2. compareTriple, named: after the whole word the future is that of preparing just the sign returned. What follows the first pair depends on the
    third setting alone.
note: Void: settings scheduled in one receiver, not record 252's families. Three alike are not told from one opposite member here. The builder: a merged family's net counts do tell them apart, as three and minus one. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSignMadeOfThreeSignsTheTwoWiresThatReturnItAndTheWordForTheThird
import Theorems.Thm_APFVoid_on_the_paid_receiver_of_235_one_fixed_word_erases_a_pair_of_settings_beside_a_held_spectator_exactly_when_the_two_are_opposite
import Definitions.Def_APFVoid_TheSameFutureTheFixedWordThatErasesAPairAndTheWordThatOffersOneBesideASpectator

set_option autoImplicit false

namespace Astra.ParityTriple235

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter

open Seeker Seeker.Knock132 Seeker.Self232 Seeker.Keep233 Seeker.Hand234 Seeker.Join235

open Seeker.Dispatch (Room keys)

open APFOne.OccupiedFlight (charge)

open APFMark.Inside (Wire twoModulators runWire)

open Astra.JoinDeletion235

open Seeker.Domain089 (context89 serveThenSettle89 afterService89)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Offer}

theorem laws (a b c : Signs) :
    triple a b c = triple b a c ∧ triple a b c = triple a c b ∧
    triple a (negSign a) c = c ∧ triple a b (negSign a) = b ∧
    triple a b (negSign b) = a ∧ triple a a a = negSign a ∧
    triple (spin a) (spin b) (spin c) = spin (triple a b c) := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide

private theorem bitValue (s : Room) (flip : Bool) (i j : Nat) :
    bitAt s (bit flip i j) = Bool.xor flip (Bool.xor (bitAt s (.var i)) (bitAt s (.var j))) := by
  have cross (e : Expr) : bitAt s (.cross e) = !(bitAt s e) := rfl
  cases flip <;> simp only [bit,Bool.false_eq_true,if_false,if_true,cross,mux] <;>
    cases bitAt s (.var i) <;> cases bitAt s (.var j) <;> rfl

private theorem stamps (flip : Bool) (s : Room) : Stamp (cut flip s) (mix flip (signAt s 0) (signAt s 1)) := by
  refine ⟨fun _ => rfl,fun i => ?_⟩
  change bitAt s (draw flip (fun u => cell u i)) = _
  have lit (z : Bool) : bitAt s (literal z) = z := by cases z <;> rfl
  simp only [draw,mux,lit,bitValue]
  let u := mix flip (signAt s 0) (signAt s 1)
  change (if u.1 then (if u.2 then cell (true,true) i else cell (true,false) i)
    else (if u.2 then cell (false,true) i else cell (false,false) i)) = cell u i
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem runWirePaid (p : paid C hr x w s) (flip : Bool) :
    paid C hr x (w.append (command flip)) (cut flip s) := by
  have h := stamps flip s
  apply appendPaid (z := cut flip s) p (command flip) ⟨_,⟨trivial,rfl⟩,rfl⟩
  · exact ⟨Sheet222.taskWith C hr s _ p.2.2.1.1 h.1,h.1,(content _ _ h.2).1⟩
  · change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (wire flip))) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Dispatch.wireCost _

private theorem outputs {a : Signs} (h : Stamp s a) : signAt s 0 = origin ∧ signAt s 1 = a := by
  obtain ⟨l,r⟩ := layout _ _ h.2
  change context89 s.2 0 = APFOccupant.HeldRing.H3 at l
  change context89 s.2 1 = stencil a at r
  constructor
  · rw [signAt,l]; rfl
  · rw [signAt,r]; rcases a with ⟨i,j⟩; cases i <;> cases j <;> rfl

private theorem pulseRun (p : paid C hr x w s) (n : Nat) :
    let y := advance s 0 n
    paid C hr x (w.append (pulses n)) y ∧ y.1 = s.1 ∧
    signAt y 0 = spin^[n] (signAt s 0) ∧ signAt y 1 = signAt s 1 := by
  induction n with
  | zero => simp only [pulses,Word.append_nil]; exact ⟨p,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨q,g,h,k⟩ := ih
    simp only [pulses,← Word.append_assoc,advance,Function.iterate_succ_apply']
    exact ⟨turnPaid q 0,g,(signTurn _ q.2.2.1.2.2 0).trans (congrArg spin h),
      (signOther _ 0 1 (by decide)).trans k⟩

theorem play (p : paid C hr x w s) (a b : Signs) :
    ∃ (u : Offer) (y : Room), paid C hr x (w.append u) y ∧
      signAt y 0 = a ∧ signAt y 1 = b ∧
      paid C hr x ((w.append u).append (command false)) (cut false y) ∧
      ∀ c : Signs, ∃ z : Room,
        paid C hr x (((w.append u).append (command false)).append (last c)) z ∧
        z.1 = s.1 ∧ Stamp z (triple a b c) := by
  obtain ⟨u,y,q,g,h,k⟩ := pairAfter p a b
  have first := runWirePaid q false
  refine ⟨u,y,q,h,k,first,fun c => ?_⟩
  have m := outputs (stamps false y)
  obtain ⟨d,g2,j,r⟩ := pulseRun first (turns c)
  have base (z : Signs) : spin^[turns z] origin = z := by
    rcases z with ⟨i,n⟩; cases i <;> cases n <;> rfl
  rw [m.1,base] at j
  rw [m.2,h,k] at r
  have final := stamps true (advance (cut false y) 0 (turns c))
  rw [j,r] at final
  refine ⟨cut true (advance (cut false y) 0 (turns c)),?_,g2.trans g,final⟩
  rw [last,← Word.append_assoc]
  exact runWirePaid d true

/-- The comparison singleton is physically written into the same stencil
    from the same paid start, with the alternative's entire charge retained. -/
theorem standard (p : paid C hr x w s) (a : Signs) :
    paid C hr x (w.append (storeWord (some a))) (stored (some a) s) ∧ Stamp (stored (some a) s) a :=
  ⟨appendPaid p _ ⟨_,⟨trivial,rfl⟩,rfl⟩ (recordLive s p.2.2.1.1 _).1 (storeCost _),forms _ _⟩

theorem profiles (p : paid C hr x w s) (q : paid C hr x v t) {a b : Signs}
    (h : Stamp s a) (k : Stamp t b) (g : s.1 = t.1) : sameFuture C x w v ↔ a = b := by
  constructor
  · intro eq
    have flag := eq gTwo (checkWord a)
    rw [(guardPaid p _).1,(guardPaid q _).1,(content _ _ h.2).2,(content _ _ k.2).2] at flag
    exact (Keep233.injective (flag.mp rfl)).symm
  · rintro rfl
    intro _ test
    apply forwardSuffix p q
    exact ⟨g,fun i => (h.1 i).trans (k.1 i).symm,fun i => (h.2 i).trans (k.2 i).symm⟩

theorem compareTriple (p : paid C hr x w s) (a b : Signs) :
    ∃ (u : Offer), ∀ c : Signs, ∃ z : Room,
      let v := ((w.append u).append (command false)).append (last c)
      paid C hr x v z ∧ ∀ survivor : Signs, sameFuture C x v
        (w.append (storeWord (some survivor))) ↔ triple a b c = survivor := by
  obtain ⟨u,_,_,_,_,_,go⟩ := play p a b
  refine ⟨u,fun c => ?_⟩
  obtain ⟨z,q,g,h⟩ := go c
  exact ⟨z,q,fun d => profiles q (standard p d).1 h (standard p d).2 g⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b0 : Bool) (a b : Signs) :
    let x := start site b0 named83
    ∃ (u : Offer), ∀ c : Signs, ∃ z : Room,
      let v := ((serveThenSettle89.append u).append (command false)).append (last c)
      paid C hr x v z ∧ ∀ survivor : Signs, sameFuture C x v
        (serveThenSettle89.append (storeWord (some survivor))) ↔ triple a b c = survivor :=
  compareTriple (launchPaid C hc hr b0) a b

end Astra.ParityTriple235
