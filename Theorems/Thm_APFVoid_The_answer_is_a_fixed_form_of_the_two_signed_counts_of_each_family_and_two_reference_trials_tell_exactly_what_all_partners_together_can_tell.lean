/-
name: APFVoid_The_answer_is_a_fixed_form_of_the_two_signed_counts_of_each_family_and_two_reference_trials_tell_exactly_what_all_partners_together_can_tell
title: The answer is a fixed form of the two signed counts of each family, and two reference trials tell exactly what all partners together can tell
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. formula, exchange, references, recover: the two counts from two trials.
 2. two, allPartners, allPartnersRight, allRooms, allRoomsRight: what is told, by answer and by room.
 3. blind: no one fixed partner is enough.
note: The contact is supplied, and so is the list of encounters. That the ring it draws belongs to both is not shown. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoSignedCountsOfAFamily
import Theorems.Thm_APFVoid_On_one_original_launch_the_answer_for_two_families_adds_in_each_cancels_in_each_passes_both_comparisons_and_leaves_nothing_of_either_member_alone

set_option autoImplicit false

noncomputable section

namespace Astra.JointCounts096

open APFPaper1.Continuation APFOne

open JointReading096 (Family J grid finalRoom score)

open TwoInputs096 (Phase answer)

private theorem push (x : Phase) (a : Family) :
    R (x::a) = R [x] + R a ∧ I (x::a) = I [x] + I a := by
  fin_cases x <;> simp [R,I] <;> omega

private theorem single (x y : Phase) :
    answer (x,y)=R [x]*(R [y]-I [y])-I [x]*(R [y]+I [y]) := by
  fin_cases x <;> fin_cases y <;> decide +kernel

private theorem row (x : Phase) (b : Family) :
    (b.map fun y => answer (x,y)).sum=R [x]*(R b-I b)-I [x]*(R b+I b) := by
  induction b with
  | nil => simp [R,I]
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,ih,single,(push y ys).1,(push y ys).2]
    ring

variable (C : NNReal) (ok : 4≤cap C gTwo) (n m : ℕ)

include ok

theorem formula (a b : Family) :
    J C n m a b=R a*(R b-I b)-I a*(R b+I b) := by
  rw [JointReading096.pairs C ok]
  induction a with
  | nil => simp [score,R,I]
  | cons x xs ih =>
    unfold score at ih ⊢
    rw [List.map_cons,List.sum_cons,ih,row,(push x xs).1,(push x xs).2]
    ring

theorem exchange (a b : Family) : J C n m a b=J C n m b a := by
  rw [formula C ok,formula C ok]; ring

theorem references (a : Family) :
    J C n m a [0]=R a-I a ∧ J C n m a [1]= -R a-I a := by
  rw [formula C ok,formula C ok]
  have h : R [0]=1 ∧ I [0]=0 ∧ R [1]=0 ∧ I [1]=1 := by decide +kernel
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  constructor <;> ring

theorem recover (a : Family) :
    (J C n m a [0] - J C n m a [1])/2=R a ∧
    (-(J C n m a [0] + J C n m a [1]))/2=I a := by
  rw [(references C ok n m a).1,(references C ok n m a).2]; omega

theorem two (a d : Family) :
    (J C n m a [0]=J C n m d [0] ∧ J C n m a [1]=J C n m d [1]) ↔
    R a=R d ∧ I a=I d := by
  rw [(references C ok n m a).1,(references C ok n m a).2,
    (references C ok n m d).1,(references C ok n m d).2]; omega

theorem allPartners (a d : Family) :
    (∀ b : Family, J C n m a b=J C n m d b) ↔ R a=R d ∧ I a=I d := by
  constructor
  · intro h; exact (two C ok n m _ _).mp ⟨h [0],h [1]⟩
  · rintro ⟨r,i⟩ b; rw [formula C ok,formula C ok,r,i]

theorem allPartnersRight (b e : Family) :
    (∀ a : Family, J C n m a b=J C n m a e) ↔ R b=R e ∧ I b=I e := by
  rw [← allPartners C ok n m b e]
  exact forall_congr' fun a => by rw [exchange C ok n m a b,exchange C ok n m a e]

/-- Two separately prepared reference trials suffice for the entire raw-room
    criterion at any common allocation admitting a singleton on the right. -/
theorem allRooms (a d : Family) (ha : a.length≤n) (hd : d.length≤n) (slots : 1≤m) :
    (∀ b : Family, b.length≤m → finalRoom (grid n m a b)=finalRoom (grid n m d b)) ↔
    R a=R d ∧ I a=I d := by
  constructor
  · intro h
    exact (two C ok n m a d).mp
      ⟨(JointReading096.raw C ok n m a [0] d [0] ha slots hd slots).mp (h [0] slots),
       (JointReading096.raw C ok n m a [1] d [1] ha slots hd slots).mp (h [1] slots)⟩
  · intro same b hb
    exact (JointReading096.raw C ok n m _ _ _ _ ha hb hd hb).mpr
      ((allPartners C ok n m a d).mpr same b)

theorem allRoomsRight (b e : Family) (hb : b.length≤m) (he : e.length≤m) (slots : 1≤n) :
    (∀ a : Family, a.length≤n → finalRoom (grid n m a b)=finalRoom (grid n m a e)) ↔
    R b=R e ∧ I b=I e := by
  have side (a : Family) (ha : a.length≤n) :
      finalRoom (grid n m a b)=finalRoom (grid n m a e) ↔
      finalRoom (grid m n b a)=finalRoom (grid m n e a) := by
    rw [JointReading096.raw C ok n m _ _ _ _ ha hb ha he,
      JointReading096.raw C ok m n _ _ _ _ hb ha he ha,exchange C ok n m a b,exchange C ok n m a e]
    simp only [JointReading096.pairs C ok]
  rw [← allRooms C ok m n b e hb he slots]
  exact forall_congr' fun a => forall_congr' (side a)

omit ok in
private theorem turnPair (x : Phase) :
    R [-x] + R [1-x] = R [x] + I [x] ∧
    I [-x] + I [1-x] = R [x] - I [x] := by
  fin_cases x <;> decide +kernel

omit ok in
private theorem signed (b : Family) : R (twin b)=R b + I b ∧ I (twin b)=R b - I b := by
  induction b with
  | nil => decide +kernel
  | cons y ys ih =>
    have h := turnPair y
    have k := push y ys
    have l := push (-y) ((1-y)::twin ys)
    have p := push (1-y) (twin ys)
    rw [twin]
    omega

/-- For each fixed right-hand family there is a nonzero signed left input
    which it misses. The two preparations can use exactly the same width. -/
theorem blind (b : Family) :
    ∃ a : Family, (R a ≠ 0 ∨ I a ≠ 0) ∧
      ∀ k l : ℕ, a.length≤k → b.length≤l →
      finalRoom (grid k l a b)=finalRoom (grid k l [] b) := by
  have make (a : Family) (ne : R a ≠ 0 ∨ I a ≠ 0)
      (h : R a*(R b-I b)-I a*(R b+I b)=0) :
      ∃ d : Family, (R d ≠ 0 ∨ I d ≠ 0) ∧
        ∀ k l : ℕ, d.length≤k → b.length≤l →
        finalRoom (grid k l d b)=finalRoom (grid k l [] b) := by
    refine ⟨a,ne,?_⟩
    intro k l ha hb
    rw [JointReading096.raw C ok k l a b [] b ha hb (by simp) hb,
      formula C ok,h,JointReading096.pairs C ok]
    rfl
  by_cases z : R b=0 ∧ I b=0
  · exact make [0] (by decide +kernel) (by rw [z.1,z.2]; ring)
  · have h := signed b
    exact make (twin b) (by omega) (by rw [h.1,h.2]; ring)

end Astra.JointCounts096
