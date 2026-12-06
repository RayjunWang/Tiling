import Theorems.RectangleTilingsCoarseLeadNetworkChart
import Theorems.RectangleTilingsPositiveAnnulus

/-! One common endpoint atlas can keep the two true wall phases. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

/-- The protected inset can have an arbitrary prescribed period residue
while staying a full chart clearance from every regular mesh level. -/
theorem exists_coarse_inset_at_wall_phase
    (mesh period fat : ℕ) (hMesh : 0 < mesh) (hPeriod : 0 < period)
    (capacity : 2 * fat + period ≤ mesh) (start grid wall : ℤ) :
    ∃ x : ℤ, start ≤ x ∧ x ≤ start + 2 * (mesh : ℤ) ∧
      x ≡ wall [ZMOD (period : ℤ)] ∧
      ∀ y : ℤ, y ≡ grid [ZMOD (mesh : ℤ)] →
        y + (fat : ℤ) ≤ x ∨ x + (fat : ℤ) ≤ y := by
  let b := grid + roundUpMultiple mesh (start - grid)
  let x := wall + roundUpMultiple period (b + (fat : ℤ) - wall)
  obtain ⟨hBM, hBL, hBH⟩ := roundUpMultiple_spec hMesh (start - grid)
  obtain ⟨hXPeriod, hXL, hXH⟩ := roundUpMultiple_spec hPeriod (b + (fat : ℤ) - wall)
  have hBM' : b ≡ grid [ZMOD (mesh : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have he : grid - b = -roundUpMultiple mesh (start - grid) := by dsimp only [b]; ring
    rw [he]
    exact dvd_neg.mpr hBM
  have hXM' : x ≡ wall [ZMOD (period : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have he : wall - x = -roundUpMultiple period (b + (fat : ℤ) - wall) := by dsimp only [x]; ring
    rw [he]
    exact dvd_neg.mpr hXPeriod
  have hB : start ≤ b ∧ b < start + (mesh : ℤ) := by dsimp only [b]; omega
  have hX : b + (fat : ℤ) ≤ x ∧ x < b + (fat : ℤ) + (period : ℤ) := by dsimp only [x]; omega
  have hM := Int.natCast_pos.mpr hMesh
  have hF := Int.natCast_nonneg fat
  have hCap : 2 * (fat : ℤ) + period ≤ mesh := by exact_mod_cast capacity
  refine ⟨x, by omega, by omega, hXM', fun y hy => ?_⟩
  rcases le_or_gt y b with h | h
  · exact Or.inl (by omega)
  · have hDiv := Int.modEq_iff_dvd.mp (hBM'.trans hy.symm)
    have hWide := Int.le_of_dvd (sub_pos.mpr h) hDiv
    exact Or.inr (by omega)

/-- Each wall has one extra safe interior level. Those levels need
only preserve the common tile period of their own actual wall. -/
structure WallPhaseAtlas (B : HalfOpenLatticeBox 3) (grid : Site 3)
    (mesh period fat reach : ℕ) where
  low : Site 3
  high : Site 3
  low_range : ∀ j, B.lower j + (reach : ℤ) ≤ low j ∧
    low j ≤ B.lower j + (reach : ℤ) + 2 * (mesh : ℤ)
  high_range : ∀ j, B.upper j - (reach : ℤ) - 2 * (mesh : ℤ) ≤ high j ∧
    high j ≤ B.upper j - (reach : ℤ)
  low_phase : ∀ j, low j ≡ B.lower j [ZMOD (period : ℤ)]
  high_phase : ∀ j, high j ≡ B.upper j [ZMOD (period : ℤ)]
  low_clear : ∀ j y, y ≡ grid j [ZMOD (mesh : ℤ)] → y + (fat : ℤ) ≤ low j ∨ low j + (fat : ℤ) ≤ y
  high_clear : ∀ j y, y ≡ grid j [ZMOD (mesh : ℤ)] → y + (fat : ℤ) ≤ high j ∨ high j + (fat : ℤ) ≤ y
  wall_clear : fat ≤ reach
  wide : ∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j

namespace WallPhaseAtlas

variable {B : HalfOpenLatticeBox 3} {grid : Site 3} {mesh period fat reach : ℕ}
  (A : WallPhaseAtlas B grid mesh period fat reach)

def Cut (j : Fin 3) (x : ℤ) : Prop :=
  IsCoarseAtlasCut B grid mesh fat j x ∨ x = A.low j ∨ x = A.high j

theorem cut_gap (hFat : fat ≤ mesh) (j : Fin 3) (x y : ℤ) (hx : A.Cut j x) (hy : A.Cut j y)
    (hxy : x < y) : (fat : ℤ) ≤ y - x := by
  have hWide := A.wide j
  have hL := A.low_range j
  have hU := A.high_range j
  have hr : (fat : ℤ) ≤ reach := Int.ofNat_le.mpr A.wall_clear
  have hF := Int.natCast_nonneg fat
  have hm := Int.natCast_nonneg mesh
  rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl
  · exact coarseAtlasCut_gap B grid mesh fat j hFat (by omega) x y hx hy hxy
  · rcases hx with rfl | rfl | ⟨h, _, _⟩
    · omega
    · omega
    · rcases A.low_clear j x h with h | h <;> omega
  · rcases hx with rfl | rfl | ⟨h, _, _⟩
    · omega
    · omega
    · rcases A.high_clear j x h with h | h <;> omega
  · rcases hy with rfl | rfl | ⟨h, _, _⟩
    · omega
    · omega
    · rcases A.low_clear j y h with h | h <;> omega
  · omega
  · omega
  · rcases hy with rfl | rfl | ⟨h, _, _⟩
    · omega
    · omega
    · rcases A.high_clear j y h with h | h <;> omega
  · omega
  · omega

end WallPhaseAtlas

theorem exists_wallPhaseAtlas (B : HalfOpenLatticeBox 3) (grid : Site 3)
    (mesh period fat reach : ℕ) (hMesh : 0 < mesh) (hPeriod : 0 < period)
    (capacity : 2 * fat + period ≤ mesh) (hR : fat ≤ reach)
    (hWide : ∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) :
    Nonempty (WallPhaseAtlas B grid mesh period fat reach) := by
  have hL (j : Fin 3) := exists_coarse_inset_at_wall_phase mesh period fat hMesh hPeriod capacity
    (B.lower j + (reach : ℤ)) (grid j) (B.lower j)
  have hR' (j : Fin 3) := exists_coarse_inset_at_wall_phase mesh period fat hMesh hPeriod capacity
    (B.upper j - (reach : ℤ) - 2 * (mesh : ℤ)) (grid j) (B.upper j)
  choose low hLow using hL
  choose high hHigh using hR'
  refine ⟨⟨low, high, fun j => ⟨(hLow j).1, (hLow j).2.1⟩, ?_, fun j => (hLow j).2.2.1,
    fun j => (hHigh j).2.2.1, fun j => (hLow j).2.2.2, fun j => (hHigh j).2.2.2, hR, hWide⟩⟩
  intro j
  have hh := hHigh j
  exact ⟨hh.1, by have ht := hh.2.1; omega⟩

end ContinuousRectangleTilings
