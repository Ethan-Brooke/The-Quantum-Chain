import AncestrySource
import ServiceMemory
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
namespace Seeker.Ancestry

def select (which side : Bool) : Fr gTwo gTwo :=
  .grid _ (.mk (0,0) which home side)
def ask (row column : Bool) : Word Fr gTwo gTwo :=
  .cons (select true row) (.single (select false column))
def key (w s : Bool) : Rec gTwo := Sum.inl (TiedGrid.wayRec w (0,0) home s)

theorem tests (m : Memory) (i j row column : Bool) :
    (∃ z, Executes step (ask row column) (start m i j) z) ↔
      (if row then i else !j) = column := by
  have first : runs (select true row) (start m i j) := by
    change ∃ t, TwoWays.firstOpen row (pattern i j home t)
    refine ⟨home,?_⟩
    cases i <;> cases j <;> cases row <;> simp [TwoWays.firstOpen,pattern,TwoWaysGrid.onlyAtJ,ports]
  have second :
      runs (select false column) (act (select true row) (start m i j)) ↔
        (if row then i else !j) = column := by
    change (∃ p, TwoWays.secondOpen column
      (TwoWaysGrid.madeFirstF home row (pattern i j) p home)) ↔ _
    have localTest : TwoWays.secondOpen column (TwoWays.gainFirst row (ports i j)) ↔
        (if row then i else !j) = column := by
      cases i <;> cases j <;> cases row <;> cases column <;> simp [TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen,ports]
    rw [← localTest]
    constructor
    · rintro ⟨p,hp⟩
      by_cases e : p = home
      · subst p
        exact hp
      · simp only [TwoWaysGrid.madeFirstF,if_neg e] at hp
        have none : ¬ TwoWays.secondOpen column zeroJ := by cases column <;> simp [TwoWays.secondOpen,zeroJ,MarkWorld.SideOpen]
        exact (none hp).elim
    · exact fun h => ⟨home,h⟩
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,_,⟨go,_⟩,_⟩
    exact second.mp go
  · intro h
    exact ⟨_,_,⟨first,rfl⟩,_,⟨second.mpr h,rfl⟩,rfl⟩

theorem askBill (r c : Bool) :
    charge (ask r c) = {key true r,key false c} := by
  simp [charge,ask,select,key,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]

theorem twoKeys (r c : Bool) : calibration gTwo (charge (ask r c)) = 2 := by
  rw [askBill]
  have e : key true r ≠ key false c := by simp [key,TiedGrid.wayRec,TwoWaysGrid.recAt]
  simp [calibration,e]

theorem possible (C : NNReal) (m : Memory) (i j row column : Bool) :
    InClass C gTwo (start m i j) ⟨gTwo,ask row column⟩ ↔
      (if row then i else !j) = column := by
  constructor
  · exact fun h => (tests _ _ _ _ _).mp h.1
  · intro h
    refine ⟨(tests _ _ _ _ _).mpr h,?_⟩
    change calibration gTwo (charge (ask row column)) ≤ C + 2
    rw [twoKeys]
    exact le_add_of_nonneg_left (by exact zero_le)

theorem twoProfiles (C : NNReal) (m : Memory) (i j k l : Bool) :
    InClass C gTwo (start m i j) = InClass C gTwo (start m k l) ↔ i = k ∧ j = l := by
  constructor
  · intro e
    have t (r c : Bool) : ((if r then i else !j) = c) ↔ ((if r then k else !l) = c) := by
      rw [← possible C m i j, ← possible C m k l,e]
    have h : (!j) = !l := (t false (!l)).mpr rfl
    exact ⟨(t true k).mpr rfl,by simpa using h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem excluded (r c : Bool) :
    key true r ∉ resource gTwo protocol.val ∧ key false c ∉ resource gTwo protocol.val := by
  rw [bill]
  exact ⟨ServiceMemory.way_unbilled _ _ _ _ _,ServiceMemory.way_unbilled _ _ _ _ _⟩

theorem fiveKeys (r c : Bool) :
    calibration gTwo (charge ((ask r c).append run)) = 5 := by
  rw [charge_append,askBill]
  change calibration gTwo ({key true r,key false c} ∪ resource gTwo protocol.val) = _
  obtain ⟨h,k⟩ := excluded r c
  have e : key true r ≠ key false c := by simp [key,TiedGrid.wayRec,TwoWaysGrid.recAt]
  have old := ServingMotion.exact_bill site
  rw [← bill] at old
  simp only [calibration] at old ⊢
  simp [Finset.insert_union,Finset.singleton_union,e,h,k,old]
  norm_num

end Seeker.Ancestry
