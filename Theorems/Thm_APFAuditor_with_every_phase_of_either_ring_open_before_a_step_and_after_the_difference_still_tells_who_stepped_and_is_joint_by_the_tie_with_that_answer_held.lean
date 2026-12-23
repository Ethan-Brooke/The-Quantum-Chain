/-
name: APFAuditor_with_every_phase_of_either_ring_open_before_a_step_and_after_the_difference_still_tells_who_stepped_and_is_joint_by_the_tie_with_that_answer_held
title: With every phase of either ring open before a step and after, the difference still tells who stepped, and is joint by the tie with that answer held
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 298 and 298A, Closet branches auditor/298-41cfc28f and auditor/298A-8243ddd0, 23 December 2026, on Sib 667 and 668 and builder 642 to 644; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Two four-phase rings, one of each. One known forward step by exactly one of them. The relative phase is read before and after.
 1. open_iff, no_side_is_every_turn_open, every_step_goes_with_it: from builder 642 and Sib's fork, copied word for word into this name space.
 2. meets, staticTie, same, shifted, anyPhase: the relative reading meets `IsJoint`, and is joint by the tie at each cut; and with both readings given either ring can be at any of its four phases at either cut.
 3. actor, decisive, actorNotOpen: yet who stepped has a side.
 4. asTie: with the members the single phase tests at the two cuts, the answer to who stepped is itself what is held jointly by the tie.
note: So B06's clause on every member of a group does not of itself cover who stepped. That yes or no can be worked out from one ring's trajectory, and has to be shown to be a member. A finite control: no preparation or service on
 B06 is claimed. `JointByTheTie` is a draft definition. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TwoRingsReadByTheirRelativePhaseBeforeAndAfterOneKnownStep

set_option autoImplicit false

namespace APFAuditor.Test298

open APFPaper1.RecordOccupant APFB06.ByTheTie

variable {m n : ℕ} {X : Type*}

/-- So what a step does to what is held is fixed by what is held. This was line 2 of Sib 666. Here it is a theorem. -/
theorem every_step_goes_with_it (r : Turns m n → X) {x y : Turns m n} (h : held r x = held r y) (z : Turns m n) :
    held r (x + z) = held r (y + z) := by
  funext w
  have := congrFun h (z + w)
  simpa [held, add_assoc] using this

/-- **1. The typing is the tree's.** Every distinction of a ring by itself has no side exactly when every turn of that ring is
open. -/
theorem no_side_is_every_turn_open (r : Turns m n → X) (x : Turns m n) (i : Fin m) :
    (∀ d : ZMod 4 → Bool, (∃ s t, d s ≠ d t) → NoSide (ofRing (n := n) i) (fun w y => heldAs w r y) {held r x} d) ↔
      ∀ t, ∃ y : Turns m n, held r y = held r x ∧ y.1 i = t := by
  constructor
  · intro h t
    obtain ⟨⟨y, hy, e⟩, _⟩ := h (fun s => decide (s = t)) ⟨t, t + 1, by revert t; decide⟩
    exact ⟨y, hy _ (Finset.mem_singleton_self _), by simpa [ofRing] using e⟩
  · rintro h d ⟨s, t, e⟩
    have go : ∀ s, ∃ y ∈ allowed (fun w y => heldAs w r y) {held r x}, ofRing (n := n) i d y = d s := by
      intro s
      obtain ⟨y, hy, q⟩ := h s
      exact ⟨y, fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hy, by rw [ofRing, q]⟩
    obtain ⟨y, hy, ey⟩ := go s
    obtain ⟨z, hz, ez⟩ := go t
    cases hs : d s <;> cases ht : d t
    · exact absurd (hs.trans ht.symm) e
    · exact ⟨⟨z, hz, ez.trans ht⟩, ⟨y, hy, ey.trans hs⟩⟩
    · exact ⟨⟨y, hy, ey.trans hs⟩, ⟨z, hz, ez.trans ht⟩⟩
    · exact absurd (hs.trans ht.symm) e

theorem open_iff (r : Turns m n → X) : WhoSteppedIsOpen r ↔ ∀ x, held r (x + one₁) = held r (x + one₂) := by
  constructor
  · intro h x
    obtain ⟨_, ⟨y, b⟩, hy, e⟩ := h (x, true)
    have b0 : b = false := e
    have q := hy _ (Finset.mem_singleton_self _)
    have q1 : held r y = held r x := congrArg Prod.fst q
    have q2 : held r (y + step b) = held r (x + one₁) := congrArg Prod.snd q
    rw [b0] at q2
    exact q2.symm.trans (every_step_goes_with_it r q1 one₂)
  · rintro h ⟨x, b⟩
    refine ⟨⟨(x, true), fun w hw => ?_, rfl⟩, ⟨(x, false), fun w hw => ?_, rfl⟩⟩ <;> rw [Finset.mem_singleton.1 hw] <;>
      refine Prod.ext rfl ?_ <;> cases b
    · exact h x
    · rfl
    · rfl
    · exact (h x).symm

theorem same (s : S) (t : ZMod 4) : both (move s t) = both s := by
  apply Prod.ext <;> funext v <;> simp [both,beforeAndAfter,move,held,diff] <;> ring

theorem shifted (s : S) (t : ZMod 4) (l i : Bool) :
    single (move s t) l i = single s l i + t := by
  cases l <;> cases i <;> simp [single,move,cut] <;> try ring

theorem anyPhase (s : S) (l i : Bool) (p : ZMod 4) :
    ∃ y, both y = both s ∧ single y l i = p := by
  exact ⟨move s (p - single s l i), same _ _, by rw [shifted]; abel⟩

theorem meets : IsJoint diff := by
  refine ⟨?_,?_,?_,0,?_⟩
  · intro x y _ i j; simp [Subsingleton.elim i j]
  · intro x y _ i j; simp [Subsingleton.elim i j]
  · intro x i
    apply (no_side_is_every_turn_open diff x i).mpr
    intro t
    obtain ⟨y,h,e⟩ := anyPhase (x,true) false true t
    exact ⟨y.1,congrArg Prod.fst h,by rw [Subsingleton.elim i 0]; exact e⟩
  · intro e
    exact absurd (congrFun e 0) (by decide)

theorem actor (x y : S) (e : both x = both y) : x.2 = y.2 := by
  have a : diff x.1 = diff y.1 := by
    simpa [both, beforeAndAfter,held] using congrFun (congrArg Prod.fst e) 0
  have b : diff (x.1 + step x.2) = diff (y.1 + step y.2) := by
    simpa [both, beforeAndAfter,held] using congrFun (congrArg Prod.snd e) 0
  have c (s : S) : diff (s.1 + step s.2) - diff s.1 = (if s.2 then 1 else -1) := by
    cases f : s.2 <;> simp [step,diff,one₁,one₂]
  have d := (c x).symm
  rw [a,b,c y] at d
  have inj : ∀ p q : Bool, (if p then (1:ZMod 4) else -1) = (if q then 1 else -1) → p = q := by decide
  exact inj _ _ d

theorem decisive (s : S) :
    HasSide theFirstStepped (fun w y => both y = w) {both s} () s.2 := by
  exact ⟨⟨s,fun w hw => (Finset.mem_singleton.1 hw).symm⟩,
    fun y hy => actor y s (hy _ (Finset.mem_singleton_self _))⟩

theorem actorNotOpen : ¬ WhoSteppedIsOpen diff := by
  intro h
  obtain ⟨_,y,hy,e⟩ := h (0,true)
  exact Bool.false_ne_true (e.symm.trans (actor y (0,true) (hy _ (Finset.mem_singleton_self _))))

theorem asTie (s : S) :
    JointByTheTie reads (fun w y => both y = w) {both s} Finset.univ (answer s) := by
  refine ⟨?_,?_,⟨true,⟨s,fun w hw => (Finset.mem_singleton.1 hw).symm⟩,?_⟩,?_⟩
  · intro x y h
    have eq (l : Bool) : single x l true = single y l true := by
      have e := h (l,true,single x l true) (Finset.mem_univ _)
      simpa [reads,eq_comm] using e
    have inc (z : S) : single z true true - single z false true = if z.2 then 1 else 0 := by
      cases t : z.2 <;> simp [single,cut,step,one₁,one₂,t]
    have e := (inc x).symm
    rw [eq,eq,inc] at e
    have inj : ∀ a b : Bool, (if a then (1:ZMod 4) else 0) = (if b then 1 else 0) → a = b := by decide
    simp [answer, inj _ _ e]
  · refine ⟨(0,true),(0,false),?_⟩
    cases e : s.2 <;> simp [answer,e]
  · intro y hy
    simp [answer,actor y s (hy _ (Finset.mem_singleton_self _))]
  · rintro ⟨l,i,p⟩ _
    obtain ⟨x,hx,ex⟩ := anyPhase s l i p
    obtain ⟨y,hy,ey⟩ := anyPhase s l i (p+1)
    refine ⟨⟨x,fun w hw => hx.trans (Finset.mem_singleton.1 hw).symm,by simp [reads,ex]⟩,
      ⟨y,fun w hw => hy.trans (Finset.mem_singleton.1 hw).symm,by simp [reads,ey]; decide⟩⟩

theorem staticTie (s : S) (l : Bool) :
    JointByTheTie (atCut l) (has l) {number l s} Finset.univ
      (fun x => decide (number l x = number l s)) := by
  have lift (v : S) (t : ZMod 4) :
      number l (move v t) = number l v := by
    unfold number
    rw [shifted, shifted]; abel
  refine ⟨?_,?_,⟨true,⟨s,fun w hw => (Finset.mem_singleton.1 hw).symm⟩,?_⟩,?_⟩
  · intro x y h
    have e (i : Bool) : single x l i = single y l i := by
      have f := h (i,single x l i) (Finset.mem_univ _)
      simpa [atCut,reads,eq_comm] using f
    have f : number l x = number l y := by unfold number; rw [e true,e false]
    exact congrArg (fun v => decide (v = number l s)) f
  · let y : S := (s.1 + one₁, s.2)
    have inc : number l y = number l s + 1 := by
      cases l <;> simp [number,single,cut,one₁,y] <;> ring
    refine ⟨s,y,?_⟩
    simp [inc]; decide
  · intro x hx
    exact decide_eq_true (hx _ (Finset.mem_singleton_self _))
  · rintro ⟨i,p⟩ _
    refine ⟨⟨move s (p-single s l i),fun w hw => (lift _ _).trans (Finset.mem_singleton.1 hw).symm,?_⟩,
      ⟨move s (p+1-single s l i),fun w hw => (lift _ _).trans (Finset.mem_singleton.1 hw).symm,?_⟩⟩
    · simp [atCut,reads,shifted]
    · simp [atCut,reads,shifted]; decide

end APFAuditor.Test298
