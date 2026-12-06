import Theorems.RectangleTilingsOrdinaryRegistryBankClearance

/-! The inward right clock carries already parked cap lanes as stationary
columns. Their literal reserve readback also covers an empty cap bank. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem inward_event_stationary_extrusion {movie : Fin 4} {M : ℕ+} {lo hi : ℤ}
    (C : LiteralMovieChronology lo hi M) (k : Fin C.count) (birth park : EventInterval)
    (hStart : birth.lower = (C.cell k.val).lower) (hCut : birth.upper = park.lower)
    (hEnd : park.upper = (C.cell k.val).upper) (hBirth : 0 < birth.width)
    (base static : Finset (Site 3)) (hStatic : static ⊆ base) :
    let extra := extrudedRegion movie lo C.height static
    maskedMovieSlice movie (park.lower - 1) extra base = static ∧
      extra ∩ extrudedRegion movie birth.lower birth.width base =
        extrudedRegion movie birth.lower birth.width static ∧
      extra ∩ extrudedRegion movie park.lower park.width base =
        extrudedRegion movie park.lower park.width static := by
  intro extra
  have hclock := C.height_cast
  have hBetween := C.cell_bounds k.isLt
  have hBirthWidth := birth.width_cast
  have hParkWidth := park.width_cast
  have hBirthCast := Int.natCast_pos.mpr hBirth
  have hEdge : lo ≤ park.lower - 1 ∧ park.lower - 1 < lo + (C.height : ℤ) := by
    have hh := park.ordered
    omega
  have sub (V : EventInterval) (hL : lo ≤ V.lower) (hU : V.upper ≤ hi) :
      extra ∩ extrudedRegion movie V.lower V.width base = extrudedRegion movie V.lower V.width static := by
    ext u
    simp only [extra, Finset.mem_inter, mem_extrudedRegion, V.width_cast]
    exact ⟨fun ⟨⟨_, _, hs⟩, hl, hu, _⟩ => ⟨hl, hu, hs⟩,
      fun ⟨hl, hu, hs⟩ => ⟨⟨hL.trans hl, by omega, hs⟩, hl, hu, hStatic hs⟩⟩
  refine ⟨?_, sub birth (by omega) (by have h := park.ordered; omega),
    sub park (by have h := birth.ordered; omega) (by omega)⟩
  ext x
  simp only [maskedMovieSlice, extra, Finset.mem_inter,
    mem_projectedRegionSlice_extrudedRegion, hEdge, true_and]
  exact ⟨And.left, fun hx => ⟨hx, hStatic hx⟩⟩

end ContinuousRectangleTilings
