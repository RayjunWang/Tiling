import Theorems.RectangleTilingsOrdinaryStationaryEnclosures
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! Select the entire stationary coarse registry with exact literal interiors. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

/-- Solve every raw stationary collar independently, on one common coarse
phase, while keeping an arbitrary native obstacle registry clear. The
literal stationary holes remain the input boxes. -/
theorem TwoAxisCondition.exists_positiveOrdinaryStationaryFamily_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat shortWidth : ℕ) (clear : ℤ),
      threshold ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh →
      ∀ {σ ν : Type} (raw : σ → HalfOpenLatticeBox 3) (own helper : σ → Fin 3)
        (native : ν → HalfOpenLatticeBox 3),
      (∀ p, (raw p).IsNestedIn B) →
      (∀ p j, (threshold : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
      (∀ p j, (raw p).lower j = B.lower j ∨ (threshold : ℤ) ≤ (raw p).lower j - B.lower j) →
      (∀ p j, (raw p).upper j = B.upper j ∨ (threshold : ℤ) ≤ B.upper j - (raw p).upper j) →
      (∀ p j, j ≠ own p → (raw p).upper j - (raw p).lower j ≤ (shortWidth : ℤ)) →
      (∀ j, (shortWidth : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
      (∀ p, 4 * (mesh : ℤ) ≤ (raw p).lower (helper p) - B.lower (helper p)) →
      (∀ p, 4 * (mesh : ℤ) ≤ B.upper (helper p) - (raw p).upper (helper p)) →
      (∀ p, finiteRegionCharge Q (raw p).finsetCells = 0) →
      (Pairwise fun p q => (raw p).SeparatedBy (raw q) (1 + 8 * (mesh : ℤ))) →
      (∀ n p, (native n).SeparatedBy (raw p) (clear + 4 * (mesh : ℤ))) →
      ∃ E : σ → HalfOpenLatticeBox 3,
        (∀ p, (raw p).IsNestedIn (E p) ∧ (E p).IsNestedIn B ∧
          ProjectedRodExterior.NonspanningTwo B (E p)) ∧
        (∀ p j, IsCoarseAtlasCut B phase mesh fat j ((E p).lower j) ∧
          IsCoarseAtlasCut B phase mesh fat j ((E p).upper j)) ∧
        (∀ p j, (raw p).lower j - (E p).lower j ≤ 4 * (mesh : ℤ) ∧
          (E p).upper j - (raw p).upper j ≤ 4 * (mesh : ℤ)) ∧
        (∀ p j, j ≠ own p → (paletteHalo (E p) 1).upper j - (paletteHalo (E p) 1).lower j ≤
          (shortWidth : ℤ) + 8 * (mesh : ℤ) + 2) ∧
        (Pairwise fun p q => (E p).SeparatedBy (E q) 1) ∧
        (∀ n p, (native n).SeparatedBy (E p) clear) ∧
        (∀ p, FiniteRegionTiling Q ((E p).finsetCells \ (raw p).finsetCells)) := by
  classical
  obtain ⟨threshold, hThreshold, solve⟩ := hQ.exists_positiveOrdinaryStationaryEnclosure_three
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM B phase mesh fat shortWidth clear hThresholdMesh hFat hMeshPeriod σ ν raw own helper native
    hNest hWidth hLo hHi hShort hAmbient hHelperLo hHelperHi hCharge hPair hClear
  have solveOne (p : σ) :=
    solve M hM B (raw p) phase mesh fat shortWidth (own p) (helper p)
      hThresholdMesh hFat hMeshPeriod (hNest p) (hWidth p) (hLo p) (hHi p) (hShort p)
      (fun j _ => hAmbient j) (hHelperLo p) (hHelperHi p) (hCharge p)
  choose E hE using solveOne
  have hGrow (p : σ) := (hE p).2.2.2.2.1
  refine ⟨E, fun p => ⟨(hE p).1, (hE p).2.1, (hE p).2.2.1⟩,
    fun p => (hE p).2.2.2.1, hGrow, ?_, ?_, ?_, fun p => (hE p).2.2.2.2.2.2⟩
  · intro p j hj
    have h := (hE p).2.2.2.2.2.1 j hj
    change (E p).upper j + 1 - ((E p).lower j - 1) ≤ (shortWidth : ℤ) + 8 * (mesh : ℤ) + 2
    omega
  · intro p q hn
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (hGrow p) (hGrow q)
    have hEq : 1 + 4 * (mesh : ℤ) + 4 * (mesh : ℤ) = 1 + 8 * (mesh : ℤ) := by ring
    rw [hEq]
    exact hPair hn
  · intro n p
    have zeroGrowth (j : Fin 3) :
        (native n).lower j - (native n).lower j ≤ (0 : ℤ) ∧
        (native n).upper j - (native n).upper j ≤ (0 : ℤ) := by simp
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ zeroGrowth (hGrow p)
    simpa only [add_zero] using hClear n p

end ContinuousRectangleTilings
