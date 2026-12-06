import Theorems.RectangleTilingsLiteralGroupedPhaseSolver

/-! Choose one early period/minimum for all target directions, then
select the phase room budgets after the actual catalogue bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

def phaseTargetBlockPalette (P : Finset (Box 4)) (movie : Fin 4) (axis : Fin 3) : Finset (Box 3) :=
  reindexPalette (phaseMovieFirstEquiv movie axis) (deleteAxisPalette P (movie.succAbove axis))

theorem TwoAxisCondition.exists_groupedTargetBlockFamily_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : Fin 3 → ℕ,
    (∀ axis, 0 < oldFat axis ∧ 0 < oldClear axis) ∧
    ∀ nativeCount carrierCount frameBound : ℕ,
    ∃ fat clear : Fin 3 → ℕ, (∀ axis, 0 < fat axis ∧ 0 < clear axis) ∧
    ∃ budget : ∀ axis : Fin 3, GroupedPhaseBudget M a (K axis) (oldFat axis) (oldClear axis)
      (fat axis) (clear axis) oldBound frameBound,
    ∀ axis : Fin 3, ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound (oldClear axis)
        (budget axis).C (budget axis).mesh frameBound B stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)) := by
  classical
  have hQ (axis : Fin 3) : TwoAxisCondition (phaseTargetBlockPalette P movie axis) :=
    (hP.deleteAxisPalette (movie.succAbove axis)).reindexPalette (phaseMovieFirstEquiv movie axis)
  choose threshold hThreshold build using fun axis => (hQ axis).exists_uniform_groupedTargetBlockSolver_three
  let axes : Finset (Fin 3) := Finset.univ
  let D := axes.sup threshold
  have hD (axis : Fin 3) : threshold axis ≤ D := Finset.le_sup (Finset.mem_univ axis)
  refine ⟨D, (hThreshold 0).trans_le (hD 0), ?_⟩
  intro M hM hHigh
  have hQM (axis : Fin 3) (R : Box 3) (hR : R ∈ phaseTargetBlockPalette P movie axis) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hR
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hB
    exact hM T hT ((movie.succAbove axis).succAbove (phaseMovieFirstEquiv movie axis j))
  choose minSide hSide next using fun axis => build axis M (hQM axis) ((hD axis).trans hHigh)
  let minimum := axes.sup minSide
  have hMinimum (axis : Fin 3) : minSide axis ≤ minimum := Finset.le_sup (Finset.mem_univ axis)
  refine ⟨minimum, (hSide 0).trans_le (hMinimum 0), ?_⟩
  intro a ha haM oldCount oldBound
  choose K oldFat oldClear hf hc next using fun axis =>
    next axis a ((hMinimum axis).trans ha) haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, (fun axis => ⟨hf axis, hc axis⟩), ?_⟩
  intro nativeCount carrierCount frameBound
  choose fat clear hFat hClear budget solve using fun axis => next axis nativeCount carrierCount frameBound
  refine ⟨fat, clear, (fun axis => ⟨hFat axis, hClear axis⟩), budget, ?_⟩
  intro axis B stationary ports G hZero
  let data : BoundaryGroupedBlockData (minSide axis) nativeCount carrierCount oldCount oldBound
      (oldClear axis) (budget axis).C (budget axis).mesh frameBound B stationary ports :=
    { G with
      old_width := fun r j k =>
        ⟨(Int.ofNat_le.mpr (hMinimum axis)).trans (G.old_width r j k).1, (G.old_width r j k).2⟩ }
  exact solve axis B stationary ports data hZero

end ContinuousRectangleTilings

