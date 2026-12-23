/-
name: APFVoid_on_the_paid_receiver_of_235_one_fixed_word_erases_a_pair_of_settings_beside_a_held_spectator_exactly_when_the_two_are_opposite
title: On the paid receiver of 235 one fixed word erases a pair of settings beside a held spectator exactly when the two are opposite
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet 3ff6f435c, astra/01a27746/join_deletion_235, 22 December 2026, on the author's word to the builder of 10:22, "Add voids work"; research,
 carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the two banks of the original receiver, from the original service, every history at the original three epsilon. Two histories are compared by all
 that can be paid for after them.
 1. orders, executedOrders: the two groupings of three settings have the same future exactly when the recorder is the ordinary one, or the last
    setting's two marks differ. ordinaryProbe: with the ordinary recorder, two opposite pairs beside one spectator are told apart.
 2. exactCut, trial: one knock of the second bank and then the relative recorder bring back the future of the control, two reference signs with no
    pair offered, exactly when the second setting is the reverse of the first.
 3. spectatorCut, spectatorLaunch: with any spectator held first, running the pair's word and leaving the whole word out have the same future
    exactly when the two settings are opposite. So it is from either original launch.
 4. orderVisible: the two inputs have ordered places. A setting and its quarter turn, exchanged, give different futures beside every spectator.
 5. noClosedReturn: no way of joining two of the four signs into one of the four makes every opposite pair neutral on both sides.
note: Void: these are three settings put through two held banks, and not record 252's families of independent members. The service of B06 is imported with its launch assumptions. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSameFutureTheFixedWordThatErasesAPairAndTheWordThatOffersOneBesideASpectator

set_option autoImplicit false

namespace Astra.JoinDeletion235

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter

open Seeker

open Seeker.Dispatch (Room)

open Seeker.Knock132 Seeker.Self232 Seeker.Keep233 Seeker.Hand234 Seeker.Join235

open Seeker.Domain089 (context89 serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Offer}

theorem rawNeg (a : Signs) : raw (negSign a) = -raw a := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> decide

/-- Both physical groupings, on one triple rather than two triples tied in one order. -/
theorem orders {l r : Room} {vl vr : Offer} (d : Bool) (a b c : Signs)
    (p : process hr x s d true a b c vl l) (q : process hr x s d false b c a vr r) :
    sameFuture C x (vl.append (recorder d)) (vr.append (recorder d)) ↔
      d = false ∨ c.1 ≠ c.2 := by
  unfold sameFuture
  rw [paidFutures p.2.1 q.2.1 (p.2.2.1.trans q.2.2.1.symm),
    arranged d true a b c l p.2.2.2.1, arranged d false b c a r q.2.2.2.1]
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,m⟩
  rcases c with ⟨n,o⟩
  cases d <;> cases i <;> cases j <;> cases k <;> cases m <;> cases n <;> cases o <;> decide

/-- The ordinary returns on two opposite pairs and the very same spectator. -/
theorem ordinaryProbe {l r : Room} {vl vr : Offer}
    (p : process hr x s false true origin (negSign origin) origin vl l)
    (q : process hr x s false true (spin origin) (negSign (spin origin)) origin vr r) :
    second false true origin (negSign origin) origin = ⟨0,-2⟩ ∧
    second false true (spin origin) (negSign (spin origin)) origin = ⟨0,2⟩ ∧
    ¬ InClass C gTwo x ⟨gTwo,Join235.offered vl false⟩ ∧
    paid C hr x (Join235.offered vr false) (readAt (finish false r)) := by
  exact ⟨by decide, by decide, fun h => (by decide : ¬ 0 ≤
    (second false true origin (negSign origin) origin).im) ((testSecond p).1.mp h),
    (testSecond q).2.2 (by decide)⟩

theorem neutral (a b : Signs) : answer a b = origin ↔ b = negSign a := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,m⟩
  cases i <;> cases j <;> cases k <;> cases m <;> decide

theorem run (p : paid C hr x w s) :
    paid C hr x (w.append cancelWord) (output s) ∧ (output s).1 = s.1 ∧
    signAt (output s) 0 = origin ∧ signAt (output s) 1 = answer (signAt s 0) (signAt s 1) := by
  obtain ⟨g,f,h⟩ := outgoing true (after 1 s)
  rw [signOther s 1 0 (by decide),signTurn s p.2.2.1.2.2 1] at h
  unfold cancelWord
  rw [← Word.append_assoc]
  exact ⟨recordPaid (turnPaid p 1) true,g,f,h⟩

private theorem agree (p : paid C hr x w s) (q : paid C hr x v t)
    (g : s.1 = t.1) (e : ∀ j, signAt s j = signAt t j) : sameFuture C x w v := by
  have ctx (j : Fin 2) := APFOccupant.HeldRing.marks_3_and_7_tell_held_states_apart _ _
    (p.2.2.1.2.2 j) (q.2.2.1.2.2 j) (congrArg Prod.fst (e j)) (congrArg Prod.snd (e j))
  have part (j : Fin 2) (i : Fin 9) := congrArg
    (fun z : APFPaper5.K1.SideAndRing.St => (Fin.cases z.1 z.2 i : Bool)) (ctx j)
  intro k u
  apply forwardSuffix p q _ u
  refine ⟨g,fun i => (p.2.2.1.2.1 i).trans (q.2.2.1.2.1 i).symm,?_⟩
  intro i
  fin_cases i
  · exact part 0 0
  · exact part 0 1
  · exact part 0 2
  · exact part 0 3
  · exact part 0 4
  · exact part 0 5
  · exact part 0 6
  · exact part 0 7
  · exact part 0 8
  · exact part 1 0
  · exact part 1 1
  · exact part 1 2
  · exact part 1 3
  · exact part 1 4
  · exact part 1 5
  · exact part 1 6
  · exact part 1 7
  · exact part 1 8

/-- Compare to doing nothing at the paid, two-origin control. A single fixed
    code check witnesses inequality for every nonopposite input. -/
theorem exactCut (p : paid C hr x w s) (q : paid C hr x v t)
    (g : s.1 = t.1) (l : signAt t 0 = origin) (r : signAt t 1 = origin) :
    sameFuture C x (w.append cancelWord) v ↔ signAt s 1 = negSign (signAt s 0) := by
  obtain ⟨done,grid,f,h⟩ := run p
  constructor
  · intro eq
    have transfer := eq gTwo (checkWord origin)
    rw [(guardPaid done _).1,(guardPaid q _).1,multiply (output s),multiply t,f,h,l,r] at transfer
    apply (neutral _ _).mp
    have value := transfer.mpr (by decide)
    have identify (u : Signs) : times origin u = decode origin → u = origin := by
      rcases u with ⟨i,j⟩
      cases i <;> cases j <;> decide
    exact identify _ value
  · intro e
    have k := (neutral _ _).mpr e
    exact agree done q (grid.trans g) (fun j => by
      fin_cases j
      · exact f.trans l.symm
      · exact h.trans (k.trans r.symm))

/-- The same blank-register control and the same pair-consuming word work
    for every ordered pair from either original launch. -/
theorem trial (p : paid C hr x w s) :
    ∃ (u : Offer) (z : Room), paid C hr x (w.append u) z ∧
      signAt z 0 = origin ∧ signAt z 1 = origin ∧
      ∀ a b : Signs, ∃ (k : Offer) (y : Room),
        paid C hr x ((w.append u).append k) y ∧ signAt y 0 = a ∧ signAt y 1 = b ∧
        paid C hr x (((w.append u).append k).append cancelWord) (output y) ∧
        (sameFuture C x (((w.append u).append k).append cancelWord) (w.append u) ↔
          b = negSign a) := by
  obtain ⟨u,z,q,_,l,r⟩ := pairAfter p origin origin
  refine ⟨u,z,q,l,r,?_⟩
  intro a b
  obtain ⟨k,y,m,g,h,j⟩ := pairAfter q a b
  exact ⟨k,y,m,h,j,(run m).1,by rw [exactCut m q g l r,h,j]⟩

theorem launchPaid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (initial : Bool) :
    paid C hr (start site initial named83) serveThenSettle89 (afterService89 named83) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,p,_⟩ := namedPrefix235 C hc hr initial
  exact p

/-- Even at the level of observations, a closed faithful four-sign return
    cannot make all opposite pairs neutral for spectators on both sides. -/
theorem noClosedReturn (join : Signs → Signs → Signs) :
    ¬ ((∀ a s, join (join a (negSign a)) s = s) ∧
       (∀ a s, join s (join a (negSign a)) = s)) := by
  rintro ⟨left,right⟩
  let e := join origin (negSign origin)
  have unit : join e (negSign e) = negSign e := left origin _
  have k := left e e
  rw [unit] at k
  have bad := (right origin (negSign e)).symm.trans k
  have free (a : Signs) : negSign a ≠ a := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> decide
  exact free e bad

private theorem advanceRun (p : paid C hr x w s) (j k : Fin 2) (ne : k ≠ j) (n : Nat) :
    paid C hr x (advanceWord w j n) (advance s j n) ∧
    (advance s j n).1 = s.1 ∧ signAt (advance s j n) j = spin^[n] (signAt s j) ∧
    signAt (advance s j n) k = signAt s k := by
  induction n with
  | zero => exact ⟨p,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨paidN,grid,h,k0⟩ := ih
    simp only [advance,Function.iterate_succ_apply',advanceWord]
    exact ⟨turnPaid paidN j,grid,
      (signTurn _ paidN.2.2.1.2.2 j).trans (congrArg spin h),
      (signOther _ j k ne).trans k0⟩

theorem returnedIff (spectator a b : Signs) : returned spectator a b = spectator ↔ b = negSign a := by
  rcases spectator with ⟨i,j⟩
  rcases a with ⟨k,l⟩
  rcases b with ⟨m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide

private theorem storedRun (p : paid C hr x w s) (l : signAt s 0 = origin) (a b : Signs) :
    paid C hr x (withPair w a b) (pairEnd s a b) ∧
    (pairEnd s a b).1 = s.1 ∧ signAt (pairEnd s a b) 0 = origin ∧
    signAt (pairEnd s a b) 1 = returned (signAt s 1) a b := by
  obtain ⟨p0,g0,e⟩ := feedPaid p true
  change (signAt (swapped s) 0,signAt (swapped s) 1) = (signAt s 1,signAt s 0) at e
  obtain ⟨p1,g1,h1,k1⟩ := advanceRun p0 0 1 (by decide) (turns a)
  obtain ⟨p2,g2,h2,k2⟩ := advanceRun p1 1 0 (by decide) (turns b)
  obtain ⟨p3,g3,f,h⟩ := run p2
  have first := congrArg Prod.fst e
  have second := congrArg Prod.snd e
  change signAt (swapped s) 0 = signAt s 1 at first
  change signAt (swapped s) 1 = signAt s 0 at second
  change signAt (pairEnd s a b) 1 =
    answer (signAt (advance (advance (swapped s) 0 (turns a)) 1 (turns b)) 0)
      (signAt (advance (advance (swapped s) 0 (turns a)) 1 (turns b)) 1) at h
  change signAt (advance (advance (swapped s) 0 (turns a)) 1 (turns b)) 0 =
    signAt (advance (swapped s) 0 (turns a)) 0 at k2
  change signAt (advance (advance (swapped s) 0 (turns a)) 1 (turns b)) 1 =
    spin^[turns b] (signAt (advance (swapped s) 0 (turns a)) 1) at h2
  change signAt (advance (swapped s) 0 (turns a)) 0 =
    spin^[turns a] (signAt (swapped s) 0) at h1
  change signAt (advance (swapped s) 0 (turns a)) 1 = signAt (swapped s) 1 at k1
  rw [k2,h1,first,h2,k1,second,l] at h
  exact ⟨p3,g3.trans (g2.trans (g1.trans g0)),f,h⟩

private theorem fixedFirst (p : paid C hr x w s) (q : paid C hr x v t)
    (g : s.1 = t.1) (l : signAt s 0 = origin) (r : signAt t 0 = origin) :
    sameFuture C x w v ↔ signAt s 1 = signAt t 1 := by
  constructor
  · intro eq
    have probeEq := eq gTwo (checkWord (code t))
    rw [(guardPaid p _).1,(guardPaid q _).1,correct t] at probeEq
    have readEq := probeEq.mpr rfl
    rw [multiply s,multiply t,l,r] at readEq
    have inj (a b : Signs) : times origin a = times origin b → a = b := by
      rcases a with ⟨i,j⟩
      rcases b with ⟨k,m⟩
      cases i <;> cases j <;> cases k <;> cases m <;> decide
    exact inj _ _ readEq
  · intro h
    apply agree p q g
    intro j
    fin_cases j
    · exact l.trans r.symm
    · exact h

/-- With the spectator already present, the pair schedule and omission of the
    entire schedule have identical paid futures exactly on the opposite pairs. -/
theorem spectatorCut (p : paid C hr x w s) (l : signAt s 0 = origin) (a b : Signs) :
    paid C hr x (withPair w a b) (pairEnd s a b) ∧
    (sameFuture C x (withPair w a b) w ↔ b = negSign a) := by
  obtain ⟨q,g,f,h⟩ := storedRun p l a b
  refine ⟨q,?_⟩
  rw [fixedFirst q p g f l,h,returnedIff]

/-- A quarter-separated pair and its exchange give different paid futures on
    every spectator. Ordered input roles remain detectable. -/
theorem orderVisible (p : paid C hr x w s) (l : signAt s 0 = origin) :
    ¬ sameFuture C x (withPair w origin (spin origin)) (withPair w (spin origin) origin) := by
  obtain ⟨q,g,f,h⟩ := storedRun p l origin (spin origin)
  obtain ⟨q',g',f',h'⟩ := storedRun p l (spin origin) origin
  rw [fixedFirst q q' (g.trans g'.symm) f f',h,h']
  generalize signAt s 1 = z
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> decide

theorem spectatorLaunch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (initial : Bool)
    (spectator : Signs) :
    let x := start site initial named83
    ∃ (u : Offer) (z : Room),
      paid C hr x (serveThenSettle89.append u) z ∧ signAt z 1 = spectator ∧
      ∀ a b : Signs,
        paid C hr x (withPair (serveThenSettle89.append u) a b) (pairEnd z a b) ∧
        (sameFuture C x (withPair (serveThenSettle89.append u) a b)
          (serveThenSettle89.append u) ↔ b = negSign a) := by
  intro x
  obtain ⟨u,z,p,_,l,r⟩ := pairAfter (launchPaid C hc hr initial) origin spectator
  exact ⟨u,z,p,r,spectatorCut p l⟩

theorem executedOrders (p : paid C hr x w s) (d : Bool) (a b c : Signs) :
    ∃ (l r : Offer) (y z : Room),
      process hr x s d true a b c (w.append l) y ∧
      process hr x s d false b c a (w.append r) z ∧
      (sameFuture C x ((w.append l).append (recorder d)) ((w.append r).append (recorder d)) ↔
        d = false ∨ c.1 ≠ c.2) := by
  obtain ⟨l,y,h⟩ := afterPrefix p d true a b c
  obtain ⟨r,z,k⟩ := afterPrefix p d false b c a
  exact ⟨l,r,y,z,h,k,orders d a b c h k⟩

end Astra.JoinDeletion235
