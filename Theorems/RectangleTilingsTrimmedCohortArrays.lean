import Theorems.RectangleTilingsStartingCollarFamilyCharge
import Theorems.RectangleTilingsRegularLeadCohortCore

/-! The literal output inventory is unchanged by starting-collar extraction. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace ProjectedArray.PhysicalCohortArrayPattern

/-- Transport an already placed output inventory across a change of input
with the same period charge. The array atoms, their positions and their
heights are definitionally preserved. -/
def withInputCharge {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U V : Finset (Site 3)} {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (A : PhysicalCohortArrayPattern P M movie U O scale gap front bound)
    (h : finiteRegionCharge (periodPalette M) U = finiteRegionCharge (periodPalette M) V) :
    PhysicalCohortArrayPattern P M movie V O scale gap front bound where
  count := A.count
  count_le := A.count_le
  array := A.array
  height := A.height
  clearance := A.clearance
  separated := A.separated
  positive := A.positive
  periodCharge := A.periodCharge.trans h

/-- A literal cohort uses the same chosen output arrays after any of its
starting G terminals have been trimmed by their selected periodic collars. -/
def trimStartingCollars {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {κ : Type*}
    {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (I : Finset κ) (raw trimmed : κ → Finset (Site 3))
    (A : PhysicalCohortArrayPattern P M movie (I.biUnion raw) O scale gap front bound)
    (hRaw : (I : Set κ).PairwiseDisjoint raw) (hTrim : (I : Set κ).PairwiseDisjoint trimmed)
    (hRead : ∀ t ∈ I, raw t = trimmed t ∨ ∃ C : StartingColumnCollar,
      raw t = C.original.gTerminal ∧ trimmed t = C.remainingG ∧
      (∀ k, (M : ℕ) ∣ C.collarWidth k) ∧
      C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1 ∧
      C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    PhysicalCohortArrayPattern P M movie (I.biUnion trimmed) O scale gap front bound :=
  A.withInputCharge (StartingColumnCollar.family_trimmed_periodCharge_eq M I raw trimmed hRaw hTrim hRead).symm

end ProjectedArray.PhysicalCohortArrayPattern

end ContinuousRectangleTilings
