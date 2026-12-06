import Theorems.RectangleTilingsScheduledWaitingStage
import Theorems.RectangleTilingsScheduledWaitingRunAbsence

/-! Apply the constructed stationary inventory to the actual non-event
cells of the literal physical movie chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The chronology itself supplies positivity, periodic height,
containment and event clearance. Thus every actual non-event cell has
a constructed original-label waiting inventory. -/
theorem LiteralMovieChronology.scheduledWaitingInventory
    {P : Finset (Box 4)} {ι β : Type} {start finish : ℤ} {M : ℕ+}
    (C : LiteralMovieChronology start finish M)
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (minimum bound gap : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval) (padding : ℕ)
    (hSpan : ambient.lower movie ≤ start ∧ finish ≤ ambient.upper movie)
    (hEvents : ∀ b ∈ bands, ∃ j < C.count, C.cell j = band b)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (hole p) movie M minimum bound gap (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (gap : ℤ))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hRuns : ∀ p ∈ I, (kind p).isBaseRun = true → ∃ b ∈ bands,
      (if (hole p).lower movie = ambient.lower movie then (band b).lower = start
        else (band b).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = ambient.upper movie then (band b).upper = finish
        else (hole p).upper movie + (padding : ℤ) ≤ (band b).upper))
    (hEnds : ∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ ambient.lower movie → ∃ b ∈ bands,
        (band b).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band b).upper) ∧
      ((hole p).upper movie ≠ ambient.upper movie → ∃ b ∈ bands,
        (band b).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band b).upper))
    (k : ℕ) (hk : k < C.count) (hNot : ∀ b ∈ bands, C.cell k ≠ band b) :
    0 < (C.cell k).width ∧ (M : ℕ) ∣ (C.cell k).width ∧
      Nonempty (ScheduledWaitingInventory P ambient I hole movie minimum bound gap kind
        (C.cell k).lower (C.cell k).width) := by
  have hWidth : (C.cell k).lower + ((C.cell k).width : ℤ) = (C.cell k).upper := by
    have h := (C.cell k).width_cast
    omega
  have hPositive : 0 < (C.cell k).width := by
    have h := C.cell_positive hk
    have hw := (C.cell k).width_cast
    omega
  have hBounds := C.cell_bounds hk
  refine ⟨hPositive, C.cell_width_dvd hk, ?_⟩
  apply exists_scheduledWaitingInventory ambient I hole movie M minimum bound gap kind bands band
    start finish (C.cell k).lower (C.cell k).width padding hPositive
    ⟨hSpan.1, hBounds.1, by rw [hWidth]; exact hBounds.2, hSpan.2⟩
    (by simpa only [hWidth] using C.non_event_cell_clear bands band hEvents k hk hNot)
    hGeom hSep hZero hRuns hEnds

end ContinuousRectangleTilings
