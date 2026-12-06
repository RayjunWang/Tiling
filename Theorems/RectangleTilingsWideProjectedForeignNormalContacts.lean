import Theorems.RectangleTilingsWideForeignNormalContacts
import Theorems.RectangleTilingsLiteralMovieAssembly

/-! A projected collector carrier can include its early normal wall
collar, retain two nonspanning coordinates, and restore the literal hole. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_wide_projectedForeignCarrier_with_normal_contacts_four_with_short_periods
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 3) (movie : Fin 4) (own : Fin 3)
      (start : ℤ) (height bound floor : ℕ) (margin : ℤ),
      C ≤ height → (M : ℕ) ∣ height → 0 ≤ margin →
      B.IsNestedIn A → (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (M : ℤ) ∣ B.upper own - B.lower own →
      (∀ j ≠ own, B.upper j - B.lower j ≤ (bound : ℤ)) →
      (B.lower own = A.lower own ∨ (C : ℤ) ≤ B.lower own - A.lower own) →
      (B.upper own = A.upper own ∨ (C : ℤ) ≤ A.upper own - B.upper own) →
      let budget := C + floor + (M : ℕ)
      (∀ j, ((max floor bound + 4 * budget : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
      (∀ j ≠ own, (B.lower j = A.lower j ∨ margin + 2 * (budget : ℤ) ≤ B.lower j - A.lower j) ∧
        (B.upper j = A.upper j ∨ margin + 2 * (budget : ℤ) ≤ A.upper j - B.upper j)) →
      ∃ E : HalfOpenLatticeBox 3, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (∀ j, (floor : ℤ) ≤ E.upper j - E.lower j) ∧
        ProjectedRodExterior.NonspanningTwo A E ∧
        (∀ j, (E.lower j = A.lower j ∨ margin < E.lower j - A.lower j) ∧
          (E.upper j = A.upper j ∨ margin < A.upper j - E.upper j)) ∧
        (∀ j, B.lower j - E.lower j < margin + 2 * (budget : ℤ) ∧
          E.upper j - B.upper j < margin + 2 * (budget : ℤ)) ∧
        (∀ j ≠ own, (M : ℤ) ∣ E.upper j - E.lower j) ∧
        FiniteRegionTiling P (extrudedRegion movie start height (E.finsetCells \ B.finsetCells)) := by
  obtain ⟨C, pad⟩ := hP.exists_wideForeignCarrier_with_normal_contacts_four_with_short_periods M hM
  refine ⟨C, ?_⟩
  intro A B movie own start height bound floor margin hHeight hPeriod hMargin hBA hWidth hOwn hShort hLo hHi
    budget hAmbient hWall
  have otherAxes : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ k ≠ j := by decide
  obtain ⟨firstAxis, secondAxis, hfo, hso, hsf⟩ := otherAxes own
  let A₄ := extrudedBox movie start height A
  let B₄ := extrudedBox movie start height B
  have hBA₄ : B₄.IsNestedIn A₄ := by
    intro j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have hle : start ≤ start + (height : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
      simpa only [A₄, B₄, extrudedBox_normal_lower, extrudedBox_normal_upper, true_and, and_true, le_refl] using hle
    · simpa only [A₄, B₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hBA k
  have hWidth₄ (j : Fin 4) : (C : ℤ) ≤ B₄.upper j - B₄.lower j := by
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [B₄, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
        Int.ofNat_le.mpr hHeight
    · simpa only [B₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hWidth k
  have hPhase₄ : (M : ℤ) ∣ B₄.upper movie - B₄.lower movie := by
    simpa only [B₄, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.natCast_dvd_natCast.mpr hPeriod
  have hOwn₄ : (M : ℤ) ∣ B₄.upper (movie.succAbove own) - B₄.lower (movie.succAbove own) := by
    simpa only [B₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hOwn
  have hShort₄ (j : Fin 3) (hj : j ≠ own) :
      B₄.upper (movie.succAbove j) - B₄.lower (movie.succAbove j) ≤ (bound : ℤ) := by
    simpa only [B₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hShort j hj
  have hAmbient₄ (j : Fin 4) (hj : j ≠ movie) :
      ((max floor bound + 4 * budget : ℕ) : ℤ) ≤ A₄.upper j - A₄.lower j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [A₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hAmbient k
  have hWall₄ (j : Fin 4) (hj : j ≠ movie) (ho : j ≠ movie.succAbove own) :
      (B₄.lower j = A₄.lower j ∨ margin + 2 * (budget : ℤ) ≤ B₄.lower j - A₄.lower j) ∧
      (B₄.upper j = A₄.upper j ∨ margin + 2 * (budget : ℤ) ≤ A₄.upper j - B₄.upper j) := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [A₄, B₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      hWall k (fun he => ho (congrArg movie.succAbove he))
  obtain ⟨E₄, hEA₄, hBE₄, hWide₄, hElo, hEhi, hWalls₄, hSide₄, hGrow₄, hFP₄, hSP₄, hTile₄⟩ :=
    pad A₄ B₄ movie (movie.succAbove own) (movie.succAbove firstAxis) (movie.succAbove secondAxis)
      floor bound margin (Fin.succAbove_ne _ _).symm (Fin.succAbove_ne _ _)
      (fun h => hfo (Fin.succAbove_right_injective h)) (Fin.succAbove_ne _ _)
      (fun h => hso (Fin.succAbove_right_injective h)) (fun h => hsf (Fin.succAbove_right_injective h)) hMargin
      hBA₄ hWidth₄ hPhase₄ hOwn₄ (hShort₄ firstAxis hfo) (hShort₄ secondAxis hso)
      (by simp only [A₄, B₄, extrudedBox_normal_lower, extrudedBox_normal_upper, and_self])
      (by simpa only [A₄, B₄, extrudedBox_transverse_lower] using hLo)
      (by simpa only [A₄, B₄, extrudedBox_transverse_upper] using hHi)
      hAmbient₄ hWall₄
  let E := projectedLatticeBox E₄ movie
  have hEA : E.IsNestedIn A := fun j => by
    simpa only [E, projectedLatticeBox, A₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      hEA₄ (movie.succAbove j)
  have hBE : B.IsNestedIn E := fun j => by
    simpa only [E, projectedLatticeBox, B₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      hBE₄ (movie.succAbove j)
  have hNS (j : Fin 3) (hj : j ≠ own) : A.lower j < E.lower j ∨ E.upper j < A.upper j := by
    have hLateral : B.lower j - E.lower j < 2 * (budget : ℤ) ∧ E.upper j - B.upper j < 2 * (budget : ℤ) := by
      simpa only [E, projectedLatticeBox, B₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
        hSide₄ (movie.succAbove j) (fun h => hj (Fin.succAbove_right_injective h))
    have hA := hAmbient j
    push_cast at hA
    have hN := hEA j
    have hB := hShort j hj
    have hBound : (bound : ℤ) ≤ ((max floor bound : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  have hTile : FiniteRegionTiling P (extrudedRegion movie start height (E.finsetCells \ B.finsetCells)) := by
    have hStart : E₄.lower movie = start := hElo.trans (extrudedBox_normal_lower _ _ _ _)
    have hEnd : E₄.upper movie = start + (height : ℤ) := hEhi.trans (extrudedBox_normal_upper _ _ _ _)
    have hEread : extrudedRegion movie start height E.finsetCells = E₄.finsetCells :=
      literalMovie_ambient_prism E₄ movie start height hStart hEnd
    rw [extrudedRegion_sdiff_set, hEread, extrudedRegion_box]
    exact hTile₄
  refine ⟨E, hEA, hBE, fun j => hWide₄ (movie.succAbove j) (Fin.succAbove_ne _ _),
    ⟨firstAxis, secondAxis, hsf.symm, hNS firstAxis hfo, hNS secondAxis hso⟩, ?_, ?_, ?_, hTile⟩
  · intro j
    simpa only [E, projectedLatticeBox, A₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      hWalls₄ (movie.succAbove j)
  · intro j
    simpa only [E, projectedLatticeBox, B₄, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      hGrow₄ (movie.succAbove j)

  · intro j hj
    have axes : ∀ p q r t : Fin 3, q ≠ p → r ≠ p → r ≠ q → t ≠ p → t = q ∨ t = r := by decide
    rcases axes own firstAxis secondAxis j hfo hso hsf hj with h | h
    · subst j
      exact hFP₄
    · subst j
      exact hSP₄

theorem TwoAxisCondition.exists_wide_projectedForeignCarrier_with_normal_contacts_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 3) (movie : Fin 4) (own : Fin 3)
      (start : ℤ) (height bound floor : ℕ) (margin : ℤ),
      C ≤ height → (M : ℕ) ∣ height → 0 ≤ margin →
      B.IsNestedIn A → (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (M : ℤ) ∣ B.upper own - B.lower own →
      (∀ j ≠ own, B.upper j - B.lower j ≤ (bound : ℤ)) →
      (B.lower own = A.lower own ∨ (C : ℤ) ≤ B.lower own - A.lower own) →
      (B.upper own = A.upper own ∨ (C : ℤ) ≤ A.upper own - B.upper own) →
      let budget := C + floor + (M : ℕ)
      (∀ j, ((max floor bound + 4 * budget : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
      (∀ j ≠ own, (B.lower j = A.lower j ∨ margin + 2 * (budget : ℤ) ≤ B.lower j - A.lower j) ∧
        (B.upper j = A.upper j ∨ margin + 2 * (budget : ℤ) ≤ A.upper j - B.upper j)) →
      ∃ E : HalfOpenLatticeBox 3, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (∀ j, (floor : ℤ) ≤ E.upper j - E.lower j) ∧
        ProjectedRodExterior.NonspanningTwo A E ∧
        (∀ j, (E.lower j = A.lower j ∨ margin < E.lower j - A.lower j) ∧
          (E.upper j = A.upper j ∨ margin < A.upper j - E.upper j)) ∧
        (∀ j, B.lower j - E.lower j < margin + 2 * (budget : ℤ) ∧
          E.upper j - B.upper j < margin + 2 * (budget : ℤ)) ∧
        FiniteRegionTiling P (extrudedRegion movie start height (E.finsetCells \ B.finsetCells)) := by
  obtain ⟨C, pad⟩ := hP.exists_wide_projectedForeignCarrier_with_normal_contacts_four_with_short_periods M hM
  refine ⟨C, ?_⟩
  intro A B movie own start height bound floor margin hHeight hPeriod hMargin hBA hWidth hOwn
    hShort hLo hHi budget hAmbient hWall
  obtain ⟨E, hEA, hBE, hFat, hNS, hWalls, hGrow, _, hTile⟩ :=
    pad A B movie own start height bound floor margin hHeight hPeriod hMargin hBA hWidth hOwn
      hShort hLo hHi hAmbient hWall
  exact ⟨E, hEA, hBE, hFat, hNS, hWalls, hGrow, hTile⟩

end ContinuousRectangleTilings
