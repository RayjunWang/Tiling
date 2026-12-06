import Theorems.RectangleTilingsAuxiliaryExportWindows
import Theorems.RectangleTilingsSourceWindowPalette

/-! Positively export a whole primitive inside its chosen protected window. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
noncomputable section

namespace ContinuousRectangleTilings

/-- A window may be selected before the primitive is retiled. The
actual export lies inside its window in every projected coordinate,
keeps the complete periodic normal interval, and retains the original
room charge. -/
theorem TwoAxisCondition.exists_primitiveExport_insideChosenWindow_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (B W : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ),
      B.lower normal < B.upper normal → (M : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      W.lower normal = B.lower normal → W.upper normal = B.upper normal →
      (∀ j ≠ normal,
        (C : ℤ) ≤ W.lower j - B.lower j ∧ (M : ℤ) ∣ W.lower j - B.lower j ∧
        W.lower j - B.lower j + 2 * (C : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j ∧
        (C : ℤ) + (M : ℤ) ≤ W.upper j - W.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let axis := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        (projectedLatticeBox Q movie).IsNestedIn W ∧
        Q.lower axis = B.lower normal ∧ Q.upper axis = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ axis, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨C, hC, build⟩ := hP.exists_primitiveExportAtWindow_four M hM
  refine ⟨C, hC, ?_⟩
  intro B W normal movie start height hN hPeriod hHeight hLo hHi hW
  obtain ⟨Q, hQlo, hQhi, hTop, hOffset, hSize, hSub, hTile, hCharge⟩ :=
    build B normal movie start height (fun j => W.lower j - B.lower j) hN.le hPeriod hHeight
      (fun j hj => ⟨(hW j hj).1, (hW j hj).2.1, (hW j hj).2.2.1⟩)
  refine ⟨Q, ?_, hQlo, hQhi, hTop, hSize, hSub, hTile, hCharge⟩
  intro j
  change W.lower j ≤ Q.lower (movie.succAbove j) ∧
    Q.lower (movie.succAbove j) ≤ Q.upper (movie.succAbove j) ∧ Q.upper (movie.succAbove j) ≤ W.upper j
  by_cases h : j = normal
  · subst j
    rw [hQlo, hQhi, hLo, hHi]
    exact ⟨le_rfl, hN.le, le_rfl⟩
  · have hj : movie.succAbove j ≠ movie.succAbove normal := fun he => h (Fin.succAbove_right_injective he)
    obtain ⟨hS₁, hS₂⟩ := hSize (movie.succAbove j) hj
    have hw := (hW j h).2.2.2
    have he := hOffset j h
    have hc : (0 : ℤ) ≤ C := Int.natCast_nonneg _
    exact ⟨by omega, by omega, by omega⟩

end ContinuousRectangleTilings

