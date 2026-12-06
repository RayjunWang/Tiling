import Theorems.RectangleTilingsCausalOutsideBirthParking
import Theorems.RectangleTilingsOutsideCellParkingMask
import Theorems.RectangleTilingsOutsideCellEmissionEdge
import Theorems.RectangleTilingsOrdinaryRegistryBankClearance

/-! A literal zero-source event retains the real scheduled recoding time.
Its final birth slice supplies the projected seed after restoring the
released wrappers, even when the birth produced nonempty arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

theorem of_actual_streamless_ordinary (physical : Finset (Site 4)) (prior native released : Finset (Site 3))
    (k : Fin C.count) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width)
    (hParkHeight : 0 < park.width) (hParkPeriod : (M : ℕ) ∣ park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width)
    (hStrict : ∀ p ∈ born.carriers, born.height p < birth.width) (hPrior : prior ⊆ base)
    (hRelease : released ⊆ base \ (native ∪ prior))
    (hReleased : FiniteRegionTiling (deleteAxisPalette P movie) released)
    (hSlice : maskedMovieSlice movie (park.lower - 1) physical base = native ∪ released)
    (hPark : physical ∩ extrudedRegion movie park.lower park.width base = extrudedRegion movie park.lower park.width native) :
    let slab := extrudedRegion movie birth.lower birth.width base
    let old := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    let mask := (physical ∩ slab) ∪ extrudedRegion movie birth.lower birth.width prior
    Disjoint mask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (mask ∪ old) birth.lower birth.width →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧
      CellPositive physical prior (OutsideCellBatch.empty (movie := movie) (base := base) k) stored next := by
  intro slab old mask hClear stage
  let E := OutsideCellBatch.empty (movie := movie) (base := base) k
  have hRays : (Finset.univ.biUnion fun p => (E.original p).cells ∪ (E.parked p).cells) = ∅ := by
    change (Finset.univ : Finset (Fin 0)).biUnion _ = ∅
    simp
  have hR : (Finset.univ.biUnion fun p => (E.original p).outgoing.footprint.finsetCells) = ∅ := by
    change (Finset.univ : Finset (Fin 0)).biUnion _ = ∅
    simp
  have hInside : (C.cell k.val).lower ≤ park.lower ∧ park.upper ≤ (C.cell k.val).upper := by
    rw [← hStart, hFinish]
    exact ⟨birth.ordered.trans hBetween.le, le_rfl⟩
  have hBirthMask : cellWorld physical prior E ∩ extrudedRegion movie birth.lower birth.width base = mask := by
    rw [cellWorld_subband_mask physical prior E birth ⟨hStart.symm.le, hBetween.le.trans (park.ordered.trans hFinish.le)⟩ hPrior,
      hRays, Finset.empty_inter, Finset.union_empty]
  have hParkMask : cellWorld physical prior E ∩ extrudedRegion movie park.lower park.width base =
      extrudedRegion movie park.lower park.width (native ∪ prior) := by
    rw [cellWorld_subband_mask physical prior E park hInside hPrior, hRays, Finset.empty_inter, Finset.union_empty,
      hPark, extrudedRegion_union_sets]
  have hRead : maskedMovieSlice movie (park.lower - 1) (cellWorld physical prior E) base = (native ∪ prior) ∪ released := by
    have hEdge : (C.cell k.val).lower ≤ park.lower - 1 := by
      have hw := birth.width_cast
      have hp := Int.natCast_pos.mpr (M.pos.trans_le hBirthHeight)
      omega
    rw [cellWorld_emission_edge physical prior E park.lower hPrior ⟨hEdge, park.ordered.trans hFinish.le⟩
      (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) (fun p => Fin.elim0 p), hR, Finset.union_empty, hSlice]
    ac_rfl
  exact of_streamless_birth_and_wait physical prior k stored born birth park hStart hBetween hFinish
    hScale hM hPeriod hBirthHeight hParkHeight hParkPeriod hStored hBorn hStrict (native ∪ prior) released
    hRelease hReleased (hBirthMask.symm ▸ hClear) (hBirthMask.symm ▸ stage) hParkMask hRead

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive
