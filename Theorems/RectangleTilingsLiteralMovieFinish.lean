import Theorems.RectangleTilingsLiteralMovieAssembly

/-! Read a closed literal movie back on the original directional region. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The final charge statement refers to the actual leftover channels,
on their literal supports inside the original punctured ambient box. -/
theorem literalDirectionalMovie_channels_zero {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (scale : ℕ) (start : ℤ) (height : ℕ) (channels : Finset (Site 4))
    (hLo : ambient.lower movie = start) (hHi : ambient.upper movie = start + (height : ℤ))
    (hStage : PositiveArrayStage (projectedLatticeBox ambient movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (I.biUnion (fun p => (B p).finsetCells) ∪ channels) start height)
    (hDis : Disjoint (I.biUnion (fun p => (B p).finsetCells)) channels)
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    finiteRegionCharge P channels = 0 := by
  apply hStage.closed_channels_charge_zero hDis
  rw [literalMovie_ambient_prism ambient movie start height hLo hHi]
  exact hZero

/-- Restoring the positively compiled channels closes the movie on the
original physical holes. This applies to arbitrary ambient height. -/
theorem literalDirectionalMovie_finish {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (scale : ℕ) (start : ℤ) (height : ℕ) (channels : Finset (Site 4))
    (hLo : ambient.lower movie = start) (hHi : ambient.upper movie = start + (height : ℤ))
    (hStage : PositiveArrayStage (projectedLatticeBox ambient movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (I.biUnion (fun p => (B p).finsetCells) ∪ channels) start height)
    (hDis : Disjoint (I.biUnion (fun p => (B p).finsetCells)) channels)
    (hChannels : FiniteRegionTiling P channels) :
    FiniteRegionTiling P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) := by
  have h := hStage.finish hDis hChannels
  rw [literalMovie_ambient_prism ambient movie start height hLo hHi] at h
  exact h

end ContinuousRectangleTilings
