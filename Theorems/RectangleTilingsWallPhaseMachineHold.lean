import Theorems.RectangleTilingsWallPhaseMachineExterior
import Theorems.RectangleTilingsStoredArrayRoomRestore
import Theorems.RectangleTilingsExactGuardedArrayMachine

/-! An empty machine-port collar can hold its exact array inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem PositiveArrayStage.hold_in_periodicRoom_of_projectedExterior
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (U : ArrayBoundary P movie scale) (base foreign room : Finset (Site 3))
    (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ height)
    (hForeign : foreign ⊆ base \ room) (hRoom : room ⊆ base)
    (hInside : U.Fits room height)
    (outside : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (foreign ∪ room)))
    (inside : FiniteRegionTiling (deleteAxisPalette P movie) (room \ U.footprintSupport)) :
    PositiveArrayStage base U U (extrudedRegion movie start height foreign) start height := by
  have hFit : U.Fits (base \ foreign) height := by
    intro p hp
    refine ⟨(hInside p hp).1, fun u hu => ?_⟩
    have hr := (hInside p hp).2 hu
    exact Finset.mem_sdiff.mpr ⟨hRoom hr, fun hf => (Finset.mem_sdiff.mp (hForeign hf)).2 hr⟩
  have hUnion : (room \ U.footprintSupport) ∪ (base \ (foreign ∪ room)) =
      base \ (foreign ∪ U.footprintSupport) := by
    ext u
    have hUS : U.footprintSupport ⊆ room := by
      apply Finset.biUnion_subset.mpr
      exact fun p hp => (hInside p hp).2
    have hA : u ∈ U.footprintSupport → u ∈ room := fun h => hUS h
    have hB : u ∈ room → u ∈ base := fun h => hRoom h
    have hD : u ∈ foreign → u ∉ room := fun h => (Finset.mem_sdiff.mp (hForeign h)).2
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hDisj : Disjoint (room \ U.footprintSupport) (base \ (foreign ∪ room)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hu).1)
  exact PositiveArrayStage.constantInventory_of_projected_tiling M U base foreign start height hM hPeriod
    (hForeign.trans Finset.sdiff_subset) hFit (hUnion ▸ inside.union outside hDisj)

/-- When either side has larger original boundary heights, keep the
same physical carriers and use the canonical M-periodic phase. -/
theorem PositiveArrayStage.hold_phaseInPeriodicRoom_of_projectedExterior
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (U : ArrayBoundary P movie scale) (base foreign room : Finset (Site 3))
    (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ height) (hHeight : (M : ℕ) ≤ height)
    (hForeign : foreign ⊆ base \ room) (hRoom : room ⊆ base)
    (hInside : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).finsetCells ⊆ room)
    (outside : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (foreign ∪ room)))
    (inside : FiniteRegionTiling (deleteAxisPalette P movie) (room \ U.footprintSupport)) :
    ArrayBoundary.PhaseMatched (M : ℕ) U (U.periodicRepresentative M) ∧
    PositiveArrayStage base (U.periodicRepresentative M) (U.periodicRepresentative M)
      (extrudedRegion movie start height foreign) start height := by
  refine ⟨U.periodicRepresentative_phase M, ?_⟩
  exact PositiveArrayStage.hold_in_periodicRoom_of_projectedExterior M (U.periodicRepresentative M) base foreign room start height
    hM hPeriod hForeign hRoom (fun p hp => ⟨(Nat.mod_lt _ M.pos).le.trans hHeight, hInside p hp⟩) outside
    (by simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using inside)

/-- Use the literal middle inventory of the guarded machine in an
empty-port collar. The exterior is the concrete wall-phase filler
around the same machine room, physical holes, and parked lanes. This
solves the room interior from its actual guarded carrier geometry. -/
theorem exists_uniform_guardedMachine_zeroPortHold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale : ℕ, minimum ≤ scale → ∀ count : ℕ, ∃ roomGap roomFloor : ℕ,
    ∀ {room : HalfOpenLatticeBox 3} {A B : ArrayBoundary P movie scale} {start : ℤ} {H mid : ℕ}
      (X : FixedOutsideSplitArrayMachine P M movie scale room A B start H mid)
      (C bound space : ℕ) (guard : ℤ) (base foreign : Finset (Site 3)),
    let U := X.parts.middleInput
    GuardedExactArrayMachineData X C bound space count guard →
    roomGap ≤ space → (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (∀ j, (M : ℤ) ∣ room.upper j - room.lower j) →
    foreign ⊆ base \ room.finsetCells → room.finsetCells ⊆ base →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ (foreign ∪ room.finsetCells)) →
    ∀ t : ℤ, ∀ height : ℕ, (M : ℕ) ∣ height → (M : ℕ) ≤ height →
    PositiveArrayStage base U U (extrudedRegion movie t height foreign) t height := by
  obtain ⟨D, hD, build⟩ := hP.exists_positiveStoredArrayRoom_three movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, build⟩ := build M hM hDM
  refine ⟨minimum, hMin, fun scale hScale count => ?_⟩
  obtain ⟨gap, floor, build⟩ := build scale hScale count
  refine ⟨gap, floor, ?_⟩
  intro room A B start H mid X C bound space guard base foreign U hData hGap hWidth hPer hForeign hRoom
    hExterior t height hPeriod hHeight
  have hg : (gap : ℤ) ≤ space := Int.ofNat_le.mpr hGap
  have hMargins (p : ArrayCarrier P) (hp : p ∈ U.carriers) (j : Fin 3) :
      room.lower j + (gap : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j ∧
      (arrayFootprint movie (U.atom p) scale).upper j + (gap : ℤ) ≤ room.upper j := by
    have h := (hData.2.1 p hp).2 j
    change room.lower j + (space : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j ∧
      (arrayFootprint movie (U.atom p) scale).upper j + (space : ℤ) ≤ room.upper j at h
    omega
  have hSep : (U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy
        (arrayFootprint movie (U.atom q) scale) (gap : ℤ) :=
    fun _ hp _ hq hn => (hData.2.2.1 hp hq hn).lower_gap hg
  have hInside := build room U hWidth hPer hData.1 hMargins hSep
  apply PositiveArrayStage.hold_in_periodicRoom_of_projectedExterior M U base foreign room.finsetCells t height
    (fun T hT => hM T hT movie) hPeriod hForeign hRoom _ hExterior hInside
  intro p hp
  refine ⟨(hData.2.1 p hp).1.le.trans hHeight, fun u hu => ?_⟩
  apply (room.mem_finsetCells_iff u).mpr
  intro j
  have h := ((arrayFootprint movie (U.atom p) scale).mem_finsetCells_iff u).mp hu j
  have hh := hMargins p hp j
  have hNat := Int.natCast_nonneg gap
  omega

end ContinuousRectangleTilings.ProjectedArray
