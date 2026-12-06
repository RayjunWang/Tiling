import Theorems.RectangleTilingsStageJoins
import Theorems.RectangleTilingsTwoAxisBands

/-! Positively fill literal phase-matched stream joins across a movie cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Two periodic directions allow a straight stream to join through
any periodic length, including zero. Only the other two widths need
the positive planar threshold. -/
theorem TwoAxisCondition.exists_originalStreamJoin_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (F : HalfOpenLatticeBox 3),
      (∀ j, F.lower j ≤ F.upper j) →
      (∀ j, movie.succAbove j ≠ normal → (minimum : ℤ) ≤ F.upper j - F.lower j) →
      (∀ j, movie.succAbove j = normal → (M : ℤ) ∣ F.upper j - F.lower j) →
      ∀ (start : ℤ) (height before after : ℕ), before ≤ height →
      M ∣ height → Nat.ModEq M before after →
      let oldTail := extrudedRegion movie (start + (before : ℤ)) (height - before) F.finsetCells
      let nextPrefix := extrudedRegion movie (start + (height : ℤ)) after F.finsetCells
      Disjoint oldTail nextPrefix ∧ FiniteRegionTiling P (oldTail ∪ nextPrefix) := by
  have hComplement : ∀ i j : Fin 4, i ≠ j →
      ∃ a b : Fin 4, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
        ∀ k : Fin 4, k ≠ a → k ≠ b → k = i ∨ k = j := by decide
  obtain ⟨a, b, hab, haM, haN, hbM, hbN, hRest⟩ := hComplement movie normal hne.symm
  obtain ⟨cutoff, fill⟩ := hP.exists_twoAxisBandTiling_threshold hab
  let minimum := cutoff + 1
  refine ⟨minimum, Nat.succ_pos _, ?_⟩
  intro M hM F hF hWide hNormal start height before after hFit hHeight hPhase oldTail nextPrefix
  let len := height - before + after
  have hPeriod : M ∣ len := phaseCorrect_join_length_dvd M height before after hFit hHeight hPhase
  let t := start + (before : ℤ)
  let B := extrudedBox movie t len F
  have hCut : t + ((height - before : ℕ) : ℤ) = start + (height : ℤ) := by
    dsimp only [t]
    rw [Nat.cast_sub hFit]
    ring
  have hJoin := extrudedRegion_append movie F.finsetCells t (height - before) after
  rw [hCut] at hJoin
  refine ⟨hJoin.1, ?_⟩
  change FiniteRegionTiling P
    (extrudedRegion movie t (height - before) F.finsetCells ∪ extrudedRegion movie (start + (height : ℤ)) after F.finsetCells)
  rw [hJoin.2, extrudedRegion_box]
  have hW (k : Fin 4) (hm : k ≠ movie) (hn : k ≠ normal) : (cutoff : ℤ) ≤ B.upper k - B.lower k := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
    change (cutoff : ℤ) ≤ (extrudedBox movie t len F).upper (movie.succAbove j) -
      (extrudedBox movie t len F).lower (movie.succAbove j)
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    exact (Int.ofNat_le.mpr (Nat.le_succ cutoff)).trans (hWide j hn)
  have hOrd (j : Fin 4) : B.lower j ≤ B.upper j := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      simp [B]
    · simpa only [B, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hF k
  have hMDiv : (M : ℤ) ∣ B.upper movie - B.lower movie := by
    simpa only [B, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.natCast_dvd_natCast.mpr hPeriod
  have hNDiv : (M : ℤ) ∣ B.upper normal - B.lower normal := by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    rw [← hj]
    simpa only [B, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hNormal j hj
  apply fill B (hW a haM haN) (hW b hbM hbN) hOrd
  intro R hR k hk hkb
  exact (Int.natCast_dvd_natCast.mpr (hM R hR k)).trans
    ((hRest k hk hkb).elim (fun h => h.symm ▸ hMDiv) (fun h => h.symm ▸ hNDiv))

end ContinuousRectangleTilings
