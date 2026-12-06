import Theorems.RectangleTilingsDirectionalFillerInterface
import Theorems.RectangleTilingsProtectedPositiveUnion
import Theorems.RectangleTilingsSpanningDirectionalFiller

/-! Fixed cap heights and their exact stationary physical slices. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

/-- A fixed positive periodic bottom height and a bounded top residue
catalogue leave an arbitrarily wide periodic middle. -/
theorem exists_directionalCapHeights (M : ℕ+) (lower upper : ℕ) :
    ∃ bottom : ℕ, lower ≤ bottom ∧ 0 < bottom ∧ (M : ℕ) ∣ bottom ∧
      ∀ central height : ℕ, bottom + upper + (M : ℕ) + central ≤ height →
      ∃ middle top : ℕ, bottom + middle + top = height ∧ central ≤ middle ∧ (M : ℕ) ∣ middle ∧
        upper ≤ top ∧ top < upper + (M : ℕ) := by
  let bottom := (lower + 1) * (M : ℕ)
  have hb : lower + 1 ≤ bottom := by
    simpa [bottom] using Nat.mul_le_mul_left (lower + 1) M.pos
  have hBottom : (M : ℕ) ∣ bottom := dvd_mul_left _ _
  refine ⟨bottom, by omega, by omega, hBottom, ?_⟩
  intro central height hHeight
  let remainder := (height - upper) % (M : ℕ)
  let top := upper + remainder
  let middle := height - top - bottom
  have hRem : remainder < (M : ℕ) := Nat.mod_lt _ M.pos
  have hN := Nat.mod_add_div (height - upper) (M : ℕ)
  change remainder + (M : ℕ) * ((height - upper) / (M : ℕ)) = height - upper at hN
  have hRemain : height - top = (M : ℕ) * ((height - upper) / (M : ℕ)) := by
    dsimp only [top]
    omega
  have hMiddle : (M : ℕ) ∣ middle := Nat.dvd_sub (by rw [hRemain]; exact dvd_mul_right _ _) hBottom
  refine ⟨middle, top, ?_, ?_, hMiddle, Nat.le_add_right _ _, ?_⟩ <;> dsimp only [middle, top] <;> omega

/-- At any height within a cap thinner than the physical minimum, the
active holes are exactly those touching its prescribed exterior face. -/
theorem DirectionalHoleAdmissible.cap_active_iff {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (upper : Bool) (height : ℕ) (hHeight : height < g₀) (z : ℤ)
    (hz : if upper then ambient.upper movie - (height : ℤ) ≤ z ∧ z < ambient.upper movie
      else ambient.lower movie ≤ z ∧ z < ambient.lower movie + (height : ℤ)) :
    (B.lower movie ≤ z ∧ z < B.upper movie) ↔
      (if upper then B.upper movie = ambient.upper movie else B.lower movie = ambient.lower movie) := by
  have hWide := h.minimum_width movie
  have hBound := h.boundary_gaps movie
  rw [DirectionalHoleKind.requiredGap.eq_def, if_pos rfl] at hBound
  cases upper
  · change ambient.lower movie ≤ z ∧ z < ambient.lower movie + (height : ℤ) at hz
    change (B.lower movie ≤ z ∧ z < B.upper movie) ↔ B.lower movie = ambient.lower movie
    constructor
    · intro hActive
      rcases hBound.1 with hh | hh
      · exact hh
      · omega
    · intro he
      exact ⟨by omega, by omega⟩
  · change ambient.upper movie - (height : ℤ) ≤ z ∧ z < ambient.upper movie at hz
    change (B.lower movie ≤ z ∧ z < B.upper movie) ↔ B.upper movie = ambient.upper movie
    constructor
    · intro hActive
      rcases hBound.2 with hh | hh
      · exact hh
      · omega
    · intro he
      exact ⟨by omega, by omega⟩

private theorem mem_insertNth_box {B : HalfOpenLatticeBox 4} (movie : Fin 4) (z : ℤ) (u : Site 3) :
    Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z u ∈ B.finsetCells ↔
      (B.lower movie ≤ z ∧ z < B.upper movie) ∧ u ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    refine ⟨by simpa only [Fin.insertNth_apply_same] using h movie, ?_⟩
    intro j
    simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h (movie.succAbove j)
  · rintro ⟨hz, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using hz
    · simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h k

/-- The exact physical cap cross-section follows from the full original
charge. It includes precisely the literal boundary-attached footprints. -/
theorem directionalCap_projected_neutral {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (holes : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M g₀ B₀ G : ℕ) (kind : ι → DirectionalHoleKind movie)
    (hGeom : ∀ p ∈ holes, DirectionalHoleAdmissible ambient (B p) movie M g₀ B₀ G (kind p))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ holes.biUnion (fun p => (B p).finsetCells)) = 0)
    (upper : Bool) (height : ℕ) (hHeight : height < g₀) (z : ℤ)
    (hInside : ambient.lower movie ≤ z ∧ z < ambient.upper movie)
    (hz : if upper then ambient.upper movie - (height : ℤ) ≤ z ∧ z < ambient.upper movie
      else ambient.lower movie ≤ z ∧ z < ambient.lower movie + (height : ℤ)) :
    let active := holes.filter fun p => if upper then (B p).upper movie = ambient.upper movie
      else (B p).lower movie = ambient.lower movie
    finiteRegionCharge (deleteAxisPalette P movie)
      ((projectedLatticeBox ambient movie).finsetCells \
        active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)) = 0 := by
  intro active
  let full := ambient.finsetCells \ holes.biUnion (fun p => (B p).finsetCells)
  have hEq : projectedRegionSlice movie z full = (projectedLatticeBox ambient movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells) := by
    ext u
    have hRead : Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z u ∈ ambient.finsetCells ↔
        u ∈ (projectedLatticeBox ambient movie).finsetCells :=
      (mem_insertNth_box (B := ambient) movie z u).trans (and_iff_right hInside)
    simp only [full, mem_projectedRegionSlice, Finset.mem_sdiff, Finset.mem_biUnion, hRead,
      active, Finset.mem_filter]
    refine and_congr_right (fun _ => not_congr ?_)
    constructor
    · rintro ⟨p, hp, hu⟩
      obtain ⟨hTime, hu⟩ := (mem_insertNth_box (B := B p) movie z u).mp hu
      exact ⟨p, ⟨hp, ((hGeom p hp).cap_active_iff upper height hHeight z hz).mp hTime⟩, hu⟩
    · rintro ⟨p, ⟨hp, hTouch⟩, hu⟩
      exact ⟨p, hp, (mem_insertNth_box (B := B p) movie z u).mpr
        ⟨((hGeom p hp).cap_active_iff upper height hHeight z hz).mpr hTouch, hu⟩⟩
  rw [← hEq]
  exact finiteRegionCharge_projectedSlice_eq_zero P movie z full hZero

end ContinuousRectangleTilings
