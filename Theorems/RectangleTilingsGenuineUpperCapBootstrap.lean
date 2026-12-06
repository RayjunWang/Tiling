import Theorems.RectangleTilingsCapBackwardEventParkingAssembly
import Theorems.RectangleTilingsActualFinalOutsidePhysical
import Theorems.RectangleTilingsIncomingSliceWaiting
import Theorems.RectangleTilingsRightEdgeStageSources

/-! Extend the genuine selected upper cap across its actual event-free
final gap. The seed is the cap's literal first positive slice; no array
room separation, cardinality bound, or additional width is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization.UpperCapMachineOutput
variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

theorem bootstrap_actualUpperCap (hTop : 0 < top)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) :
    ∃ input : ArrayBoundary P movie scale,
      input.PhaseMatched M Z.array ∧ input.carriers = Z.array.carriers ∧
      input.footprintSupport = Z.array.footprintSupport ∧
      S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie ∧
      PositiveArrayStage (projectedLatticeBox A movie).finsetCells input (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top)
          (projectedLatticeBox A movie).finsetCells) ∪
          (Z.channels ∪ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes))
        S.finalOutsideCut (S.finalOutsideWidth + top) := by
  let base := (projectedLatticeBox A movie).finsetCells
  let face := A.upper movie - (top : ℤ)
  have hGapEnd : S.finalOutsideCut + (S.finalOutsideWidth : ℤ) = face := by
    rw [S.finalOutsideWidth_cast]
    dsimp only [face]
    ring
  have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  by_cases hz : S.finalOutsideWidth = 0
  · have hCut : S.finalOutsideCut = face := by simpa only [hz, Nat.cast_zero, add_zero] using hGapEnd
    refine ⟨Z.array, ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩, rfl, rfl, hEnd, ?_⟩
    have he : extrudedRegion movie face 0 Z.capCrossingLanes = ∅ := by simp [extrudedRegion]
    simpa only [hz, Nat.zero_add, hCut, he, Finset.union_empty] using Z.stage
  have hGap : S.finalOutsideCut < face := by
    have hp := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hz)
    omega
  have hFull := W.finalPhysical_reserve_exact hNest hGap
  let physical := S.finalPhysicalBase
  have hPhysical : physical ⊆ base := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    have hi := (Finset.mem_filter.mp hp).1
    have hn : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => hNest p hi (movie.succAbove j)
    exact hn.finsetCells_subset
  have hNativeAt : projectedRegionSlice movie face
      (W.wrappedPhysical ∩ extrudedRegion movie face top base) = physical := by
    have hs := congrArg (projectedRegionSlice movie face) hFull
    have hzCap : face ≤ face ∧ face < face + (top : ℤ) :=
      ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr hTop)⟩
    have hzFull : S.finalOutsideCut ≤ face ∧ face < S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) := by
      have hn := Int.natCast_nonneg S.finalOutsideWidth
      rw [hEnd]
      dsimp only [face]
      exact ⟨by omega, by have hp := Int.natCast_pos.mpr hTop; omega⟩
    rw [projectedRegionSlice_clippedSlab _ _ _ _ _ _ hzFull] at hs
    rw [projectedRegionSlice_clippedSlab _ _ _ _ _ _ hzCap]
    exact hs.symm.trans (by
      ext x
      exact (mem_projectedRegionSlice_extrudedRegion movie S.finalOutsideCut face
        (S.finalOutsideWidth + top) physical x).trans (and_iff_right hzFull))
  have hPortsAt : projectedRegionSlice movie face Z.channels = Z.capCrossingLanes := by
    ext x
    simp only [mem_projectedRegionSlice, ← Z.ports.cover, capCrossingLanes, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact ⟨p, hp, (Z.ports.footprint_mem_iff p x).mpr hx⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨p, hp, (Z.ports.footprint_mem_iff p x).mp hx⟩
  have hReserveAt : projectedRegionSlice movie face
      ((W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪ Z.channels) =
        physical ∪ Z.capCrossingLanes := by
    have he : projectedRegionSlice movie face
        ((W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪ Z.channels) =
        projectedRegionSlice movie face (W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪
          projectedRegionSlice movie face Z.channels := by
      ext x
      simp only [mem_projectedRegionSlice, Finset.mem_union]
    rw [he, hNativeAt, hPortsAt]
  obtain ⟨hMask, hHeld, hSeed⟩ := Z.stage.incomingSlice_positive hTop
    (fun p hp => by rw [Z.array_heights p hp]; exact hTop)
    (fun p hp => (Finset.notMem_empty p hp).elim) (physical ∪ Z.capCrossingLanes) hReserveAt
  have hGapNative : W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth base =
      extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth physical := by
    ext u
    constructor
    · intro hu
      obtain ⟨hw, hs⟩ := Finset.mem_inter.mp hu
      obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hs
      have he : u ∈ W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base :=
        Finset.mem_inter.mpr ⟨hw, (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, by push_cast; omega, hb⟩⟩
      rw [← hFull] at he
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, ((mem_extrudedRegion _ _ _ _ _).mp he).2.2⟩
    · intro hu
      obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      have he : u ∈ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) physical :=
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, by push_cast; omega, hp⟩
      rw [hFull] at he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩⟩
  let held := Z.array.periodicRepresentative M
  have hPhase : held.PhaseMatched M Z.array := ArrayBoundary.phaseMatched_symm (Z.array.periodicRepresentative_phase M)
  have hWait : PositiveArrayStage base held held
      (extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth (physical ∪ Z.capCrossingLanes))
      S.finalOutsideCut S.finalOutsideWidth := by
    apply PositiveArrayStage.constantInventory_of_projected_tiling M held base _ _ _ hM S.finalOutsideWidth_dvd hMask
    · intro p hp
      refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) S.finalOutsideWidth_dvd), ?_⟩
      intro x hx
      exact hHeld (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
    · simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using hSeed
  have hWaitReserve : extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth (physical ∪ Z.capCrossingLanes) =
      (W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth base) ∪
        extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes := by
    rw [hGapNative]
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  rw [hWaitReserve] at hWait
  have hCap : PositiveArrayStage base Z.array (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪ Z.channels)
      (S.finalOutsideCut + (S.finalOutsideWidth : ℤ)) top := hGapEnd.symm ▸ Z.stage
  have hWhole := hWait.appendFinal hCap hM S.finalOutsideWidth_dvd hPhase
  have hSlabs := (extrudedRegion_append movie base S.finalOutsideCut S.finalOutsideWidth top).2
  rw [hGapEnd] at hSlabs
  have hUnion :
      ((W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth base) ∪
        extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes) ∪
      ((W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪ Z.channels) =
        (W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base) ∪
          (Z.channels ∪ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes) := by
    rw [← hSlabs]
    ext u
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [hUnion] at hWhole
  exact ⟨held, hPhase, hPhase.1, hPhase.footprintSupport_eq, hEnd, hWhole⟩

end ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings

