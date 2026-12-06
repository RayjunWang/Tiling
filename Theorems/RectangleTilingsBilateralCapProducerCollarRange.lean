import Theorems.RectangleTilingsRealizedBilateralCapGuardPackage

/-! The actual cap source collars fit the true phase interval when the
two reserved end bands leave one collector-collar height between them. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)

theorem bilateralCapProducer_sourceCollar_range {M a K packetGap : ℕ}
    (q : InsetCapProducerIndex L U → Site 2) (band : InsetCapProducerIndex L U → ℤ)
    (height wide lead outputHeight collarHeight : ℕ) (lowerBand upperBand : EventInterval)
    (X : ∀ i, ExteriorReceiver P M a K packetGap
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (insetCapProducerUpper L U i))
        height wide lead (insetCapProducerUpper L U i)))
    (hRef : ∀ i, (X i).reflected = insetCapProducerUpper L U i)
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hBand : ∀ i, if insetCapProducerUpper L U i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hGap : lowerBand.upper + (collarHeight : ℤ) ≤ upperBand.lower) :
    ∀ i, lo ≤ (X i).sourceCollarStart collarHeight ∧ (X i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≤ hi := by
  have hL := lowerBand.ordered
  have hU := upperBand.ordered
  intro i
  have hb := hBand i
  cases i with
  | inl i =>
    change lowerBand.lower ≤ band (.inl i) ∧ _ at hb
    simp only [ExteriorReceiver.sourceCollarStart, hRef, insetCapProducerUpper, Sum.elim_inl,
      Bool.false_eq_true, if_false, capEscapeTurnStart, capEscapeLeadTail, tailPrismBox,
      Fin.cons_zero, Nat.cast_add]
    push_cast at hb
    constructor <;> omega
  | inr i =>
    change upperBand.lower ≤ band (.inr i) ∧ _ at hb
    simp only [ExteriorReceiver.sourceCollarStart, hRef, insetCapProducerUpper, Sum.elim_inr,
      if_true, capEscapeTurnStart, capEscapeLeadTail, tailPrismBox, Fin.cons_zero, Nat.cast_add]
    push_cast at hb
    constructor <;> omega

end ContinuousRectangleTilings
