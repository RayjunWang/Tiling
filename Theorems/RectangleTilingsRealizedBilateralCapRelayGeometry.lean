import Theorems.RectangleTilingsRealizedBilateralCapRelaySelection
import Theorems.RectangleTilingsRealizedBilateralCapGuardPackage
import Theorems.RectangleTilingsCapTopologyLiteralReadback
import Theorems.RectangleTilingsCapTopologyRegistryBounds

/-! The selected cap data directly supplies literal producer objects,
topology registry, and every cap-side collector guard. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

def topologyCell (i : InsetCapProducerIndex L U) : Fin 4 → HalfOpenLatticeBox 3 :=
  capEscapeTopologyCell (insetCapProducerCorner L U i) (D.q i) (insetCapProducerCut L U i)
    (capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i)) p.height p.wide p.lead
    (insetCapProducerUpper L U i) (decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2))

def seed (i : InsetCapProducerIndex L U) : HalfOpenLatticeBox 3 := producerWindowSeed (D.receiver i) (square p.wide (D.q i))

def producer (hFine : 0 < p.fine) (hWide : 0 < p.wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * p.fine ≤ p.margin) : InsetCapProducerIndex L U → LiteralProducer (tailLatticeBox A) := by
  intro i
  cases i with
  | inl i =>
    exact L.cornerProducer i (D.q (.inl i)) (capEscapeTurnStart (D.band (.inl i)) p.lead p.outputHeight false)
      p.height p.wide p.lead p.margin hFine hWide hB hMargin (D.left i).q_margin
  | inr i =>
    exact U.cornerProducer i (D.q (.inr i)) (capEscapeTurnStart (D.band (.inr i)) p.lead p.outputHeight true)
      p.height p.wide p.lead p.margin hFine hWide hB hMargin (D.right i).q_margin

theorem producer_cells (hFine : 0 < p.fine) (hWide : 0 < p.wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * p.fine ≤ p.margin) (i : InsetCapProducerIndex L U) :
    (D.producer hFine hWide hB hMargin i).cells = D.body i := by
  cases i with
  | inl i => exact L.cornerProducer_cells i _ _ _ _ _ _ hFine hWide hB hMargin (D.left i).q_margin
  | inr i => exact U.cornerProducer_cells i _ _ _ _ _ _ hFine hWide hB hMargin (D.right i).q_margin

theorem producer_registry (hFine : 0 < p.fine) (hWide : 0 < p.wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * p.fine ≤ p.margin) (i : InsetCapProducerIndex L U) :
    (D.producer hFine hWide hB hMargin i).registry = Finset.univ.image (D.topologyCell i) := by
  cases i with
  | inl i => exact L.cornerProducer_registry i _ _ _ _ _ _ hFine hWide hB hMargin (D.left i).q_margin
  | inr i => exact U.cornerProducer_registry i _ _ _ _ _ _ hFine hWide hB hMargin (D.right i).q_margin

theorem guard_package (guard : ℕ) (hFine : 0 < p.fine) (hGuard : 0 < guard)
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hGap : lowerBand.upper + (guard : ℤ) ≤ upperBand.lower)
    (hWide : ∀ j : Fin 2, 2 * p.reach + (guard : ℤ) ≤ A.upper j.succ - A.lower j.succ)
    (hLead : guard + (p.a * p.M + p.packetGap) ≤ p.lead)
    (hOutput : p.a * p.M + p.packetGap ≤ p.outputHeight) (hGeometry : guard ≤ p.geometryGap)
    (hForeignOrder : ∀ r ∈ J, (foreign r).lower 0 ≤ (foreign r).upper 0) :
    (Pairwise fun i j => (D.seed i).SeparatedBy (D.seed j) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v w, (D.topologyCell i v).SeparatedBy (D.topologyCell j w) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v, (D.seed i).SeparatedBy (D.topologyCell j v) (guard : ℤ)) ∧
    (∀ i v, v ≠ 3 → (D.seed i).SeparatedBy (D.topologyCell i v) (guard : ℤ)) ∧
    (∀ i r, r ∈ J → (D.seed i).SeparatedBy (foreign r) (guard : ℤ)) := by
  apply realizedBilateralCap_guard_package L U D.q D.band
    (fun i => capEscapeEnvelope (insetCapProducerCorner L U i) (D.q i) p.wide)
    p.height p.wide p.lead p.outputHeight guard lowerBand upperBand p.reach D.receiver hFine hGuard hLower hUpper
  · intro i
    cases i with
    | inl i => exact (D.left i).band_bounds
    | inr i => exact (D.right i).band_bounds
  · exact hGap
  · exact fun i => (D.witness i).near_corner
  · exact hWide
  · exact fun i => (D.witness i).reflected_eq
  · exact fun i => (D.witness i).envelope
  · exact hLead
  · exact hOutput
  · exact hForeignOrder
  · intro i r hr
    have hf := (D.witness i).foreign_clear r hr
    exact ⟨hf.2.2.2.1.weaken_gap (Int.ofNat_le.mpr hGeometry), hf.2.2.2.2.weaken_gap (Int.ofNat_le.mpr hGeometry)⟩

theorem rod_width (i : InsetCapProducerIndex L U) :
    ∀ v j, j ≠ capEscapeTopologyNormal v →
      (D.topologyCell i v).upper j - (D.topologyCell i v).lower j ≤
        ((max p.height (max p.wide (3 * p.fine)) : ℕ) : ℤ) := by
  apply capEscapeTopologyCell_rod_width
  intro j
  cases i with
  | inl i => exact ((L.corner_data i.val i.property).2.1 j).2.2.le
  | inr i => exact ((U.corner_data i.val i.property).2.1 j).2.2.le

end ContinuousRectangleTilings.RealizedBilateralCapRelayData
