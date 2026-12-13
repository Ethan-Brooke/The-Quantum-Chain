/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 154
name: APFSeeker_the_frame_statements_for_local_frames_and_port_readings
title: Frame in the local frames and port readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 154, Frame154.lean and its original source and build records.
statement: At the two actual source cuts, overlaying any identical link tables cannot transmit the sender mark by a common word that completes on both. The overlay is supplied. Only the even-link histories above have been lifted from the named preparation with their full admission and price.
-/
import Definitions.Def_APFSeeker_TheFrameForLocalFramesAndPortReadings

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.Quarter APFPaper6.TurnRule3

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (pairKey writeServe)

open Seeker.Signal152 (before)

open Seeker.Trial150 (launch)

open Seeker.Trial153 (toReceiver)

open Seeker.Route153 (arrival)

open Seeker.Receiver153 (listen)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.TwoHomes145 (remote extra)

open Seeker.Dispatch (keys)

namespace Seeker.Frame154

theorem runsFrom {c d : Ctx} (gs : Choices) (w : Word Fr c d) (s : St c) (z : StQ d) :
    Executes stepQO w (present gs s) z ↔ ∃ y, z = present gs y ∧ Executes step w s y := by
  induction gs generalizing z with
  | nil => exact at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world w s z
  | cons a rest ih =>
    -- The generic induction hypothesis must hold at every intermediate presentation.
    change Executes stepQO w (gaugeQO a.1 a.2 (present rest s)) z ↔ _
    rw [a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran]
    constructor
    · rintro ⟨u,rfl,ran⟩
      obtain ⟨y,rfl,hy⟩ := (ih u).mp ran
      exact ⟨y,rfl,hy⟩
    · rintro ⟨y,rfl,hy⟩
      exact ⟨present rest y,rfl,(ih _).mpr ⟨y,rfl,hy⟩⟩

theorem admitted (C : NNReal) {c : Ctx} (gs : Choices) (s : St c) (w : WordFrom Fr c) :
    InClassQO C c (present gs s) w ↔ InClass C c s w :=
  after_any_turns_from_even_links_what_can_follow_is_the_one_worlds C c s gs w

private theorem kept {c : Ctx} (gs : Choices) (s : St c) :
    ((present gs s).1.1.1,(present gs s).2) = (s.1.1,s.2) := by
  induction gs with
  | nil => rfl
  | cons a rest ih => exact ih

theorem task (C : NNReal) (hr : Respects C) (gs : Choices) (s : St gTwo) (p : V3) :
    (∀ d ∈ (alignTwo C hr p).carried,
      d.val (Return.cls C ((present gs s).1.1,(present gs s).2)) = true) ↔
      (∀ d ∈ (alignTwo C hr p).carried, d.val (Return.cls C s) = true) := by
  have book := congrArg Prod.fst (kept gs s)
  have marks := congrArg Prod.snd (kept gs s)
  have each (d) (hd : d ∈ (alignTwo C hr p).carried) :
      d.val (Return.cls C ((present gs s).1.1,(present gs s).2)) = d.val (Return.cls C s) := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hd
    rcases Finset.mem_insert.mp ha with e | m
    · subst a
      change (present gs s).1.1.1 (pairKey p) = s.1.1 (pairKey p)
      exact congrFun book _
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      exact congrArg (APFMark.Inside.sideAt _ _ i) marks
  exact ⟨fun h d hd => (each d hd).symm.trans (h d hd),
         fun h d hd => (each d hd).trans (h d hd)⟩

theorem canRun {c d : Ctx} (gs : Choices) (w : Word Fr c d) (s : St c) :
    (∃ z, Executes stepQO w (present gs s) z) ↔ ∃ y, Executes step w s y := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨y,_,hy⟩ := (runsFrom gs w s z).mp h
    exact ⟨y,hy⟩
  · rintro ⟨y,h⟩
    exact ⟨_,(runsFrom gs w s _).mpr ⟨y,rfl,h⟩⟩

private theorem carry (C : NNReal) (hr : Respects C) (gs : Choices) (b : Bool)
    (w : Trial150.LocalWord) (s : St gTwo) (addresses : Finset (Rec gTwo))
    (amount : Nat) (sites : Set V3) (go : Executes step w (launch b) s)
    (paid : charge w = addresses) (val : calibration gTwo addresses = (amount : NNReal))
    (holds : ∀ p ∈ sites, ∀ d ∈ (alignTwo C hr p).carried, d.val (Return.cls C s) = true) :
    TrialFacts C hr gs b w s addresses amount sites := by
  refine ⟨(runsFrom gs w (launch b) _).mpr ⟨s,rfl,go⟩,?_,paid,?_,?_,?_⟩
  · rw [admitted]
    change ((∃ z, Executes step w (launch b) z) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [paid,val,and_iff_right ⟨s,go⟩]
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [paid,val,mul_comm]
  · exact fun p hp => (task C hr gs s p).mpr (holds p hp)
  · intro j u
    rw [admitted,Close124.fitsAfter C w go,paid,canRun]

/-- A change of local frame preserves the actual 153 branch admission and the
two registered service families. The source's two offered words stay distinct. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    (∃ pr : Pr gTwo, pr.val = ⟨gTwo,writeServe remote⟩ ∧
      pr ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    ∃ n : Fin 4, ∀ gs : Choices,
      (∀ t k z, Executes stepQO (toReceiver n t k) (present gs (launch b)) z ↔
        k = t ∧ z = present gs (arrival k (before n t))) ∧
      (∀ t, TrialFacts C hr gs b (toReceiver n t t) (arrival t (before n t)) keys 3 {site}) ∧
      TrialFacts C hr gs b ((toReceiver n false false).append listen) (remoteEnd (before n false))
        (insert extra keys) 4 {site,remote} ∧
      ¬ InClassQO C gTwo (present gs (launch b)) ⟨gTwo,(toReceiver n true true).append listen⟩ := by
  obtain ⟨orig,occ,member,n,cuts,prefixes,_,_,bright,dark⟩ := Trial153.named C hc hr b
  refine ⟨orig,occ,member,n,fun gs => ⟨?_,?_,?_,fun h => dark ((admitted C gs _ _).mp h)⟩⟩
  · intro t k z
    rw [runsFrom]
    constructor
    · rintro ⟨y,rfl,hy⟩
      obtain ⟨ok,rfl⟩ := (cuts t k y).mp hy
      exact ⟨ok,rfl⟩
    · rintro ⟨ok,rfl⟩
      exact ⟨_,rfl,(cuts t k _).mpr ⟨ok,rfl⟩⟩
  · intro t
    have h := prefixes t
    apply carry C hr gs b _ _ _ _ _ h.1 h.2.2.2.1 (ServingMotion.exact_bill site)
    intro p hp
    obtain rfl : p = site := hp
    exact h.2.2.1
  · apply carry C hr gs b _ _ _ _ _ bright.1 bright.2.2.2.1 TwoHomes145.size
    intro p hp
    exact bright.2.2.1 p (by simpa using hp)

/-- Even with curvature supplied, each common fragment computes the grid, book,
and both link tables without consulting the marks. Its guard can still fail. -/
private theorem sameNext {c d : Ctx} (f : Fr c d) {a b : StQ c} (eq : a.1 = b.1) :
    (actQO f a).1 = (actQO f b).1 := by
  rcases a with ⟨x,m⟩
  rcases b with ⟨y,n⟩
  change x = y at eq
  subst y
  cases f <;> rfl

theorem commonLinkedWord {c d : Ctx} (w : Word Fr c d) {a b : StQ c} {x y : StQ d}
    (eq : a.1 = b.1) (hx : Executes stepQO w a x) (hy : Executes stepQO w b y) : x.1 = y.1 := by
  induction w with
  | nil => subst x; subst y; exact eq
  | cons f rest ih =>
    obtain ⟨_,⟨_,rfl⟩,rx⟩ := hx
    obtain ⟨_,⟨_,rfl⟩,ry⟩ := hy
    exact ih (sameNext f eq) rx ry

/-- At the two actual source cuts, overlaying any identical link tables
cannot transmit the sender mark by a common word that completes on both.
The overlay is supplied. Only the even-link histories above have been lifted
from the named preparation with their full admission and price. -/
theorem suppliedLinks {c : Ctx} (L : LinksQ × LinksQ) (n : Fin 4) (w : Word Fr gTwo c)
    {x y : StQ c}
    (hx : Executes stepQO w (((before n false).1,L),(before n false).2) x)
    (hy : Executes stepQO w (((before n true).1,L),(before n true).2) y) : x.1 = y.1 := by
  apply commonLinkedWord w _ hx hy
  exact congrArg (fun s => (s,L))
    ((FarSignal152.launchGrid n false).trans (FarSignal152.launchGrid n true).symm)

end Seeker.Frame154
