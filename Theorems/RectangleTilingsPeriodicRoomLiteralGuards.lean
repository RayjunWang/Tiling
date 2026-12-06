import Theorems.RectangleTilingsActualEventGuardInventory
import Theorems.RectangleTilingsArrayMachineRoomPlacement
import Theorems.RectangleTilingsSparsePaletteSeparation

/-! Place a fixed periodic workspace beyond every actual event guard. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.of_right_guard {d : ℕ}
    {room raw guard : HalfOpenLatticeBox d} {reach : ℕ} {gap : ℤ}
    (hRoom : room.SeparatedBy (paletteHalo raw reach) gap)
    (hGuard : ∀ j, raw.lower j - guard.lower j ≤ (reach : ℤ) ∧
      guard.upper j - raw.upper j ≤ (reach : ℤ)) : room.SeparatedBy guard gap := by
  obtain ⟨j, hj⟩ := hRoom
  obtain ⟨hl, hu⟩ := hGuard j
  refine ⟨j, ?_⟩
  change room.upper j + gap ≤ raw.lower j - (reach : ℤ) ∨
    raw.upper j + (reach : ℤ) + gap ≤ room.lower j at hj
  exact hj.imp (fun h => by omega) (fun h => by omega)

/-- The room is selected from a prescribed large cell and clears the
complete guard around every original hole, including unbounded runs.
Any later actual guard inside the same halo is cleared at once. -/
theorem exists_periodicRoom_avoiding_literalGuards {ι : Type*}
    (rawAmbient : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (I : Finset ι)
    (cell : HalfOpenLatticeBox 3) (M : ℕ+) (length : Fin 3 → ℕ)
    (g0 bound G reach margin gap : ℕ)
    (hRaw : ∀ p ∈ I, DirectionalHoleAdmissible rawAmbient (B p) movie M g0 bound G (kind p))
    (hLength : ∀ j, 0 < length j ∧ (M : ℕ) ∣ length j)
    (hWide : ∀ j, ((((I.card + 1) * ((length j + (bound + 2 * reach) + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ)
      + 2 * (margin : ℤ) ≤ cell.upper j - cell.lower j) :
    ∃ R : HalfOpenLatticeBox 3, R.IsNestedIn cell ∧
      (∀ j, cell.lower j + (margin : ℤ) ≤ R.lower j ∧ R.upper j + (margin : ℤ) ≤ cell.upper j) ∧
      (∀ j, R.upper j - R.lower j = (length j : ℤ)) ∧
      (∀ j, R.lower j ≡ cell.lower j + (margin : ℤ) [ZMOD (M : ℤ)]) ∧
      ∀ p ∈ I, ∀ W : HalfOpenLatticeBox 3,
        (∀ j, (projectedLatticeBox (B p) movie).lower j - W.lower j ≤ (reach : ℤ) ∧
          W.upper j - (projectedLatticeBox (B p) movie).upper j ≤ (reach : ℤ)) →
        R.SeparatedBy W (gap : ℤ) := by
  let F (p : ι) := projectedLatticeBox (B p) movie
  let E (p : ι) := paletteHalo (F p) reach
  have hOrder (p : ι) (hp : p ∈ I) (j : Fin 3) : (E p).lower j ≤ (E p).upper j := by
    have h : (F p).lower j ≤ (F p).upper j := ((hRaw p hp).nested (movie.succAbove j)).2.1
    change (F p).lower j - (reach : ℤ) ≤ (F p).upper j + (reach : ℤ)
    have hn := Int.natCast_nonneg reach
    omega
  have hShort (p : ι) (hp : p ∈ I) :
      ∃ j, (E p).upper j - (E p).lower j ≤ ((bound + 2 * reach : ℕ) : ℤ) := by
    obtain ⟨j, k, hne, hJ, hK⟩ := (hRaw p hp).two_projected_short_axes
    refine ⟨j, ?_⟩
    change (F p).upper j + (reach : ℤ) - ((F p).lower j - (reach : ℤ)) ≤ _
    change (F p).upper j - (F p).lower j ≤ (bound : ℤ) at hJ
    push_cast
    omega
  obtain ⟨R, hMargin, hSize, hPhase, hClear⟩ := exists_periodicRoom_avoiding_shortSides cell I E M length
    (bound + 2 * reach) margin gap hLength hOrder hShort hWide
  refine ⟨R, ?_, hMargin, hSize, hPhase, fun p hp W hW => (hClear p hp).of_right_guard hW⟩
  intro j
  have hl := (hMargin j).1
  have hu := (hMargin j).2
  have hs := hSize j
  have hm := Int.natCast_nonneg margin
  have hL := Int.natCast_nonneg (length j)
  exact ⟨by omega, by omega, by omega⟩

end ContinuousRectangleTilings

