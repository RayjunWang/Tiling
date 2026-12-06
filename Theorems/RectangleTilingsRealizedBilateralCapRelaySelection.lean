import Theorems.RectangleTilingsRealizedBilateralCapRelayData

/-! Apply the actual two-sided cap selection directly, preserving the
true left/right corner index and choosing every physical outlet once. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

def realizedBilateralCapRelayData_of_selection {ι ν : Type} {P : Finset (Box 3)}
    (p : InsetCapRelayParameters) (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (lo hi : ℤ)
    (J : Finset ν) (foreign : ν → HalfOpenLatticeBox 3) (lowerBand upperBand : EventInterval)
    (hSides : ∀ upper : Bool,
      ∃ S : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine
        (phaseCapSideCut lo hi upper) (phaseCapSideDepth A lo hi upper) upper,
        InsetCapRelayCallback p A B S J foreign (if upper then upperBand else lowerBand)) :
    Σ (CL : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false),
      Σ (CU : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true),
      RealizedBilateralCapRelayData p A B lo hi CL CU J foreign lowerBand upperBand := by
  apply Classical.choice
  obtain ⟨CL, hCL⟩ := hSides false
  obtain ⟨CU, hCU⟩ := hSides true
  obtain ⟨pack⟩ := exists_realizedBilateralCapRelayData CL CU hCL hCU
  exact ⟨⟨CL, CU, pack⟩⟩

end ContinuousRectangleTilings
