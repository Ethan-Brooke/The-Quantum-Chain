/-
name: APFVoid_from_one_starting_field_all_the_words_that_end_in_the_four_packet_form_end_in_the_same_four_packets
title: From one starting field, all the words that end in the four-packet form end in the same four packets
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the four-port merge, Closet void/four-port-merge-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. calibrated: every choice of four packets passes the seven readings of the reference.
 2. preimage: a word that ends in a field passing them began in such a field, and turned it as a whole by some quarters and did nothing else.
 3. noChoice: so two words, from any memories and contexts over one starting field, that both end in the four-packet form have the same four packets, one by one.
note: So the four packets cannot be chosen by a path in the original grammar. It does not shut out another realization. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourPacketsBesideTheReferenceAndAFieldTurnedAsAWhole
import Theorems.Thm_APFVoid_four_packets_at_four_places_are_merged_by_one_fixed_paid_word_into_a_room_that_keeps_their_sum_alone_and_no_one_word_can_prepare_two_different_choices
import Theorems.Thm_APFVoid_if_the_isolated_reference_passes_seven_readings_every_command_that_moved_the_field_was_a_turn_so_the_second_port_stays_empty
import Definitions.Def_APFVoid_FourPacketsAtFourPlacesOnTheGridTheWordThatMergesThemAndTheQuestionAfterIt
import Definitions.Def_APFVoid_ACommandAListOfThemAndItsRunOnAField

set_option autoImplicit false

noncomputable section

namespace Astra.FourPortSource

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne APFSib.Links

open TwoWaysGrid (JField zeroJ onlyAtJ)

open TicksBeforePair (site)

open SpatialEndpoint093 (Reference twoBack)

open FourPortMerge (inputs load port inRoom independent)

open FixedReference093 (home)

theorem calibrated (a b c d : GaussianInt) : Reference (lineup a b c d) := by
  refine ⟨0,(independent a b c d 0).2,?_⟩
  intro k
  fin_cases k <;> simp [lineup,inputs,load,FourPortMerge.packet,port,site,twoBack,
    MarkGrid.behind,WriterBoundary.addField,TwoWays.jadd,nadd,CornerScalar.field,
    CornerScalar.joint,CornerScalar.num,TwoWays.cmul,onlyAtJ,Seeker.Coupling.source,zeroJ,V3.ext_iff]

private theorem zeroSpin (F : JField) : spun 0 F = F := by
  funext p q; simp [spun,turnJointAt,jointPow,iPow_zero]

private theorem addSpin (n m : ZMod 4) (F : JField) :
    spun n (spun m F) = spun (n+m) F := by
  funext p q; simp [spun,turnJointAt,jointPow,iPow_add]

/-- The two cyclic clocks and the projections have no preimage at the seven
calibration samples. Every actual step with such an output is a uniform turn
or leaves the grid field alone. Marks and guards may differ at every step. -/
private theorem backwards {g h : Ctx} (f : Fr g h) (x : St g)
    (ok : Reference (act f x).1.2) :
    Reference x.1.2 ∧ ∃ n : ZMod 4, (act f x).1.2 = spun n x.1.2 := by
  cases f with
  | marks => exact ⟨ok,0,(zeroSpin _).symm⟩
  | knockBoth => exact ⟨SpatialEndpoint093.phaseBefore (fun _ _ => 1) ok,1,rfl⟩
  | grid _ op =>
    cases op with
    | rd | rdPair => exact ⟨ok,0,(zeroSpin _).symm⟩
    | mk w p s => exact (SpatialEndpoint093.lastWayMake _ w p s ok).elim
    | mkPair p s => exact (SpatialEndpoint093.lastPairMake _ p s ok).elim
    | tick1 =>
      change Reference (TwoWaysGrid.tickFirst _ x.1.2) at ok
      rw [← (SpatialReadback093.flatClocks _ _).1] at ok
      exact (SpatialEndpoint093.lastForward _ true _ _ ok).elim
    | tick2 =>
      change Reference (TwoWaysGrid.tickSecond _ x.1.2) at ok
      rw [← (SpatialReadback093.flatClocks _ _).2] at ok
      exact (SpatialEndpoint093.lastForward _ false _ _ ok).elim

theorem preimage {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (run : Executes step w x y) (ok : Reference y.1.2) :
    Reference x.1.2 ∧ ∃ n : ZMod 4, y.1.2 = spun n x.1.2 := by
  induction w with
  | nil => cases run; exact ⟨ok,0,(zeroSpin _).symm⟩
  | cons f w ih =>
    rcases run with ⟨_,⟨_,rfl⟩,tail⟩
    obtain ⟨mid,n,ending⟩ := ih _ _ tail ok
    obtain ⟨start,m,beginning⟩ := backwards f x mid
    exact ⟨start,n+m,by rw [ending,beginning,addSpin]⟩

private theorem homeFree (n : ZMod 4) (fixed : jointPow n home = home) : n = 0 := by
  have read : (jointPow n home).1.r = 1 := congrArg (fun j : TwoWays.Joint2 => j.1.r) fixed
  fin_cases n
  · rfl
  · change (0 : ℤ) = 1 at read; omega
  · change (-1 : ℤ) = 1 at read; omega
  · change (0 : ℤ) = 1 at read; omega

/-- Even two different executed words from different memories over one starting
field must deliver identical four-port coefficients, if both hit the interface. -/
theorem noChoice {g j h k : Ctx} (u : Word Fr g h) (v : Word Fr j k)
    (x : St g) (y : St j) (s : St h) (t : St k)
    (same : x.1.2 = y.1.2) (left : Executes step u x s) (right : Executes step v y t)
    (a b c d e f i z : GaussianInt)
    (first : s.1.2 = lineup a b c d) (second : t.1.2 = lineup e f i z) :
    s.1.2 = t.1.2 ∧ ∀ p : Fin 4, ![a,b,c,d] p = ![e,f,i,z] p := by
  obtain ⟨_,m,hm⟩ := preimage u x s (left) (first ▸ calibrated a b c d)
  obtain ⟨_,n,hn⟩ := preimage v y t (right) (second ▸ calibrated e f i z)
  have relative : t.1.2 = spun (n-m) s.1.2 := by
    rw [hm,addSpin,sub_add_cancel,hn,same]
  have sh : s.1.2 site site = home := first ▸ (independent a b c d 0).2
  have th : t.1.2 site site = home := second ▸ (independent e f i z 0).2
  have homeTest := congrFun (congrFun relative site) site
  change t.1.2 site site = jointPow (n-m) (s.1.2 site site) at homeTest
  rw [sh,th] at homeTest
  rw [homeFree _ homeTest.symm,zeroSpin] at relative
  refine ⟨relative.symm,?_⟩
  intro p
  let read (F : JField) : GaussianInt :=
    let j := (F site (port p)).1
    ⟨j.y,j.z⟩
  have eq := congrArg read (first.symm.trans (relative.symm.trans second))
  exact (independent a b c d p).1.symm.trans (eq.trans (independent e f i z p).1)

end Astra.FourPortSource
