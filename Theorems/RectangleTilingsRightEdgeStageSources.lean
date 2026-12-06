import Theorems.RectangleTilingsForwardSuffixGapReadback
import Theorems.RectangleTilingsOutgoingSliceWaiting
import Theorems.RectangleTilingsPrefixArrayStages

/-! Right-edge seeds are derived from real positive local stage
certificates.  Neither projected positivity nor a waiting stage is a
constructor hypothesis.  The streamless branch retains original birth
atoms and previously stored stationary array columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem ArrayBoundary.PhaseMatched.footprintSupport_eq
    {P : Finset (Box 4)} {movie : Fin 4} {scale M : ℕ} {A B : ArrayBoundary P movie scale}
    (h : A.PhaseMatched M B) : A.footprintSupport = B.footprintSupport := by
  unfold ArrayBoundary.footprintSupport
  rw [h.1]
  apply Finset.biUnion_congr rfl
  intro p _
  rfl

inductive RightEdgeStageSource {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (M : ℕ+) (base : Finset (Site 3)) (world : Finset (Site 4))
    (output : ArrayBoundary P movie scale) (edge : ℤ) : Prop where
  | constant (held : ArrayBoundary P movie scale) (lo : ℤ) (height : ℕ)
      (positive : 0 < height) (endpoint : lo + (height : ℤ) = edge)
      (stage : PositiveArrayStage base held held
        (world ∩ extrudedRegion movie lo height base) lo height)
      (phase : held.PhaseMatched M output)
  | strict (input held : ArrayBoundary P movie scale) (lo : ℤ) (height : ℕ)
      (positive : 0 < height) (endpoint : lo + (height : ℤ) = edge)
      (stage : PositiveArrayStage base input held
        (world ∩ extrudedRegion movie lo height base) lo height)
      (input_height : ∀ p ∈ input.carriers, input.height p < height)
      (output_height : ∀ p ∈ held.carriers, held.height p < height)
      (phase : held.PhaseMatched M output)
  | streamless_birth (stored born : ArrayBoundary P movie scale) (lo : ℤ) (height : ℕ)
      (positive : 0 < height) (endpoint : lo + (height : ℤ) = edge)
      (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
        ((world ∩ extrudedRegion movie lo height base) ∪
          extrudedRegion movie lo height stored.footprintSupport) lo height)
      (birth_height : ∀ p ∈ born.carriers, born.height p < height)
      (stored_inside : stored.footprintSupport ⊆ base)
      (stored_clear : Disjoint (world ∩ extrudedRegion movie lo height base)
        (extrudedRegion movie lo height stored.footprintSupport))
      (output_support : output.footprintSupport = stored.footprintSupport ∪ born.footprintSupport)

namespace RightEdgeStageSource

theorem projected_seed {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {base : Finset (Site 3)} {world : Finset (Site 4)}
    {output : ArrayBoundary P movie scale} {edge : ℤ}
    (H : RightEdgeStageSource M base world output edge) :
    let physical := maskedMovieSlice movie (edge - 1) world base
    physical ⊆ base ∧ output.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ output.footprintSupport)) := by
  intro physical
  cases H with
  | constant held lo height hp he stage phase =>
      have hz : lo ≤ edge - 1 ∧ edge - 1 < lo + (height : ℤ) := by
        have hh := Int.natCast_pos.mpr hp
        omega
      have hRead := projectedRegionSlice_clippedSlab movie (edge - 1) lo height world base hz
      obtain ⟨hPhys, hFit, hPos⟩ := stage.constantInventory_slice_positive (edge - 1) hz physical hRead
      rw [phase.footprintSupport_eq] at hFit hPos
      exact ⟨hPhys, hFit, hPos⟩
  | strict input held lo height hp he stage hi ho phase =>
      have hz : lo ≤ edge - 1 ∧ edge - 1 < lo + (height : ℤ) := by
        have hh := Int.natCast_pos.mpr hp
        omega
      have hRead : projectedRegionSlice movie (lo + (height : ℤ) - 1)
          (world ∩ extrudedRegion movie lo height base) = physical := by
        rw [he]
        exact projectedRegionSlice_clippedSlab movie (edge - 1) lo height world base hz
      obtain ⟨hPhys, hFit, hPos⟩ := stage.outgoingSlice_positive hp hi ho physical hRead
      rw [phase.footprintSupport_eq] at hFit hPos
      exact ⟨hPhys, hFit, hPos⟩
  | streamless_birth stored born lo height hp he stage hBorn hStored hClear hSupport =>
      let z := lo + (height : ℤ) - 1
      have hz : lo ≤ z ∧ z < lo + (height : ℤ) := by
        have hh := Int.natCast_pos.mpr hp
        dsimp only [z]
        omega
      have hPhysRead : projectedRegionSlice movie z (world ∩ extrudedRegion movie lo height base) = physical := by
        have hz' : z = edge - 1 := by dsimp only [z]; omega
        rw [hz']
        exact projectedRegionSlice_clippedSlab movie (edge - 1) lo height world base (hz' ▸ hz)
      have hStoredRead : projectedRegionSlice movie z (extrudedRegion movie lo height stored.footprintSupport) =
          stored.footprintSupport := by
        ext x
        exact (mem_projectedRegionSlice_extrudedRegion movie lo z height stored.footprintSupport x).trans (and_iff_right hz)
      have hRead : projectedRegionSlice movie z ((world ∩ extrudedRegion movie lo height base) ∪
          extrudedRegion movie lo height stored.footprintSupport) = physical ∪ stored.footprintSupport := by
        have hUnion : projectedRegionSlice movie z ((world ∩ extrudedRegion movie lo height base) ∪
            extrudedRegion movie lo height stored.footprintSupport) =
              projectedRegionSlice movie z (world ∩ extrudedRegion movie lo height base) ∪
                projectedRegionSlice movie z (extrudedRegion movie lo height stored.footprintSupport) := by
          ext x
          simp only [mem_projectedRegionSlice, Finset.mem_union]
        rw [hUnion, hPhysRead, hStoredRead]
      obtain ⟨hAll, hBornFit, hPositive⟩ := stage.outgoingSlice_positive hp
        (by simp [ArrayBoundary.empty]) hBorn (physical ∪ stored.footprintSupport) hRead
      have hStoredFit : stored.footprintSupport ⊆ base \ physical := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨hStored hx, ?_⟩
        intro hxP
        have hxW : x ∈ projectedRegionSlice movie z (world ∩ extrudedRegion movie lo height base) := by rwa [hPhysRead]
        have hxS : x ∈ projectedRegionSlice movie z (extrudedRegion movie lo height stored.footprintSupport) := by rwa [hStoredRead]
        exact Finset.disjoint_left.mp hClear ((mem_projectedRegionSlice movie z _ x).mp hxW)
          ((mem_projectedRegionSlice movie z _ x).mp hxS)
      have hOutputFit : output.footprintSupport ⊆ base \ physical := by
        rw [hSupport]
        refine Finset.union_subset hStoredFit ?_
        intro x hx
        have hb := Finset.mem_sdiff.mp (hBornFit hx)
        exact Finset.mem_sdiff.mpr ⟨hb.1, fun hxP => hb.2 (Finset.mem_union_left _ hxP)⟩
      have hRegion : base \ ((physical ∪ stored.footprintSupport) ∪ born.footprintSupport) =
          base \ (physical ∪ output.footprintSupport) := by rw [hSupport, Finset.union_assoc]
      rw [hRegion] at hPositive
      exact ⟨Finset.subset_union_left.trans hAll, hOutputFit, hPositive⟩

end RightEdgeStageSource

end ContinuousRectangleTilings.ProjectedArray
