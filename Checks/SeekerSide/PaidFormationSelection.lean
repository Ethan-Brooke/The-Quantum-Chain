import RecordedArrival
import Definitions.Def_APFB07Target_A2OverFamiliesThatSettleExactlyTheTargetAndBWAsTheCountermodelsNegationWithRegimeRsSelection

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFB07Target
open APFOne.TurnWriter APFOne.RemoteRepair APFOne.RecordedArrival

namespace APFOne.FormationSelection

/-- Paid formation is a fact about the continuation class, even though no
collection of the recorded sides can recover it. -/
theorem paid_arrival_descends (C : NNReal) (p : V3) :
    APFB01.Descends (InClass C gTwo) (paidArrival C p) := by
  refine ⟨fun c => ∃ t, APFB01.physicalClass (InClass C gTwo) t = c ∧ paidArrival C p t,
    fun x => ⟨fun hx => ⟨x,rfl,hx⟩,?_⟩⟩
  rintro ⟨t,equalClass,w,z,y,absent,run,arrived,suffix⟩
  exact ⟨w,z,y,absent,run,arrived.trans equalClass,suffix⟩

/-- Pass 285's exact definitions on every original one-world distinction.
Prices, floor, capacity, and the represented target are independent arguments. -/
abbrev recorded {T : Type} (goal : St gTwo → T) (price : Dist gTwo → NNReal)
    (floor limit : NNReal) : Interface NNReal where
  State := St gTwo
  Dist := Dist gTwo
  read d := d.val
  eps := price
  floor := floor
  cap := limit
  Target := T
  target := goal

/-- Even the one-way test excludes every family, for any tariffs and budget. -/
theorem no_family_recovers_paid_formation (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (different : parity p ≠ parity q) (price : Dist gTwo → NNReal) (floor limit : NNReal)
    (F : Finset (Dist gTwo)) :
    let I := recorded (paidArrival C p) price floor limit
    ¬ Settles I F ∧ ¬ Admissible I F ∧ ¬ AdmissibleLoosely I F := by
  dsimp only
  have sides : SameReadings (recorded (paidArrival C p) price floor limit) F
      (occTwo p) (target p q) := fun d _ => congrFun (identical_sides p q) d
  have yes := named_arrives C hC p
  have no := two_site_does_not_arrive C hC p q different
  have obstruction : ¬ Settles (recorded (paidArrival C p) price floor limit) F :=
    fun finds => no (Eq.mp (finds _ _ sides) yes)
  exact ⟨obstruction,fun adm => obstruction (fun x y s => (adm.1 x y).mp s),
    fun adm => obstruction adm.1⟩

/-- The control uses precisely the three original tasks as its representational target.
The family settles that target on all preparations and lies in the original capacity at unit tariff. -/
theorem actual_family_settles_its_task (C : NNReal) (hC : 1 ≤ C) (p : V3) :
    let F := heldTwo p
    let I := recorded (fun x (d : {d : Dist gTwo // d ∈ F}) => d.val.val x)
      (fun _ => 1) 1 (cap C gTwo)
    Admissible I F := by
  dsimp only
  constructor
  · intro x y
    constructor
    · intro same
      exact funext (fun d => same d.val d.property)
    · intro same d hd
      exact congrFun same ⟨d,hd⟩
  · refine ⟨fun _ _ => le_refl _,?_⟩
    have size : (heldTwo p).card ≤ 3 := by
      calc
        _ ≤ (Finset.univ.image dMarksTwo).card + 1 := Finset.card_insert_le _ _
        _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 3 := by decide
    have hcost : ((heldTwo p).card : NNReal) ≤ 3 := by exact_mod_cast size
    have enough := (ServingMotion.admitted_from_start C hC p Finset.univ).2
    rw [ServingMotion.exact_bill] at enough
    simpa [cost,recorded] using hcost.trans enough

#print axioms paid_arrival_descends
#print axioms no_family_recovers_paid_formation
#print axioms actual_family_settles_its_task
end APFOne.FormationSelection
