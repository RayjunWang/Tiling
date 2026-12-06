import Theorems.RectangleTilingsRealizedBilateralCapRelaySelection
import Theorems.RectangleTilingsBilateralCapProducerCollarRange
import Theorems.RectangleTilingsCapTopologyLiteralReadback

/-! The actual selected bilateral relay cells stay inside the central
phase slab. The original cap cells themselves remain outside that slab. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.RealizedBilateralCapRelayData

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι ν : Type} {P : Finset (Box 3)} {p : InsetCapRelayParameters}
  {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {lo hi : ℤ}
  {L : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false}
  {U : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true}
  {J : Finset ν} {foreign : ν → HalfOpenLatticeBox 3} {lowerBand upperBand : EventInterval}
  (D : RealizedBilateralCapRelayData p A B lo hi L U J foreign lowerBand upperBand)

theorem normal_direction (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (i : InsetCapProducerIndex L U) :
    if insetCapProducerUpper L U i then
      capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i) + (p.height : ℤ) ≤ insetCapProducerCut L U i
    else insetCapProducerCut L U i ≤ capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i) := by
  cases i with
  | inl i =>
    have hb := (D.left i).band_bounds
    change lowerBand.lower ≤ D.band (.inl i) ∧ _ at hb
    change lo ≤ D.band (.inl i)
    omega
  | inr i =>
    have hb := (D.right i).band_bounds
    change upperBand.lower ≤ D.band (.inr i) ∧ D.band (.inr i) + _ ≤ upperBand.upper at hb
    change D.band (.inr i) + (p.lead : ℤ) + p.outputHeight + p.height ≤ hi
    push_cast at hb
    omega

theorem literal_topology_nested (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (i : InsetCapProducerIndex L U) :
    ∀ v, (D.cell i v).IsNestedIn (capEscapeTopologyCell (insetCapProducerCorner L U i) (D.q i) (insetCapProducerCut L U i)
      (capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i)) p.height p.wide p.lead
      (insetCapProducerUpper L U i) (decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2)) v) := by
  apply capEscapeLeadCell_nested_topologyCell_of_geometry
  · intro j
    cases i with
    | inl i => exact ((L.corner_data i.val i.property).2.2 j).2.1
    | inr i => exact ((U.corner_data i.val i.property).2.2 j).2.1
  · exact D.normal_direction hLower hUpper i
  · have ht := (D.witness i).turn_gap
    change (if decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2) then
      (insetCapProducerCorner L U i).upper 1 + (p.fat : ℤ) ≤ D.q i 1
      else D.q i 1 + (p.wide : ℤ) + p.fat ≤ (insetCapProducerCorner L U i).lower 1) at ht
    have hf : (0 : ℤ) ≤ p.fat := Int.natCast_nonneg _
    cases h : decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2) <;>
      simp only [h, Bool.false_eq_true, if_false, if_true] at ht ⊢ <;> omega

theorem relay_nested (hB : B.IsNestedIn (tailLatticeBox A))
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hGap : lowerBand.upper ≤ upperBand.lower) :
    ∀ i v, (D.cell i v).IsNestedIn (A.axisSlab 0 lo hi) := by
  have hL := lowerBand.ordered
  have hU := upperBand.ordered
  have hReserved (i : InsetCapProducerIndex L U) :
      lo ≤ capReservedLower (insetCapProducerCut L U i) (D.band i) (insetCapProducerUpper L U i) ∧
      capReservedUpper (insetCapProducerCut L U i) (D.band i) p.height p.lead p.outputHeight (insetCapProducerUpper L U i) ≤ hi := by
    cases i with
    | inl i =>
      have hb := (D.left i).band_bounds
      change lowerBand.lower ≤ D.band (.inl i) ∧ D.band (.inl i) + _ ≤ lowerBand.upper at hb
      change lo ≤ lo ∧ D.band (.inl i) + (p.height : ℤ) + p.lead + p.outputHeight ≤ hi
      push_cast at hb
      exact ⟨le_rfl, by omega⟩
    | inr i =>
      have hb := (D.right i).band_bounds
      change upperBand.lower ≤ D.band (.inr i) ∧ _ at hb
      change lo ≤ D.band (.inr i) ∧ hi ≤ hi
      exact ⟨by omega, le_rfl⟩
  intro i v
  have hC : (insetCapProducerCorner L U i).IsNestedIn (tailLatticeBox A) := by
    cases i with
    | inl i => exact (L.corner_data i.val i.property).2.2
    | inr i => exact (U.corner_data i.val i.property).2.2
  have hSquare : (square p.wide (D.q i)).IsNestedIn (tailLatticeBox A) := by
    intro j
    have hs := (D.witness i).square_inside j
    exact ⟨(hB j).1.trans hs.1, hs.2.1, hs.2.2.trans (hB j).2.2⟩
  have hEnvelope : (capEscapeEnvelope (insetCapProducerCorner L U i) (D.q i) p.wide).IsNestedIn (tailLatticeBox A) := by
    intro j
    exact ⟨le_min (hC j).1 (hSquare j).1,
      (min_le_left _ _).trans ((hC j).2.1.trans (le_max_left _ _)), max_le (hC j).2.2 (hSquare j).2.2⟩
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · have ht := capEscapeTopologyCell_reserved_normal (insetCapProducerCorner L U i) (D.q i) (insetCapProducerCut L U i)
      (capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i)) (D.band i)
      p.height p.wide p.lead p.outputHeight (insetCapProducerUpper L U i)
      (decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2)) rfl (D.normal_direction hLower hUpper i) v
    have hn := D.literal_topology_nested hLower hUpper i v 0
    exact ⟨(hReserved i).1.trans (ht.1.trans hn.1), hn.2.1, hn.2.2.trans (ht.2.trans (hReserved i).2)⟩
  · have hc := (D.witness i).envelope v k
    exact ⟨(hEnvelope k).1.trans hc.1, hc.2.1, hc.2.2.trans (hEnvelope k).2.2⟩

theorem sourceCollar_range (collarHeight : ℕ) (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hGap : lowerBand.upper + (collarHeight : ℤ) ≤ upperBand.lower) :
    ∀ i, lo ≤ (D.receiver i).sourceCollarStart collarHeight ∧
      (D.receiver i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≤ hi := by
  apply bilateralCapProducer_sourceCollar_range L U D.q D.band p.height p.wide p.lead p.outputHeight collarHeight
    lowerBand upperBand D.receiver (fun i => (D.witness i).reflected_eq) hLower hUpper
  · intro i
    cases i with
    | inl i => exact (D.left i).band_bounds
    | inr i => exact (D.right i).band_bounds
  · exact hGap

end ContinuousRectangleTilings.RealizedBilateralCapRelayData
