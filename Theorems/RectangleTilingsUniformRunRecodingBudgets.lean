import Theorems.RectangleTilingsActualRunRecodingLayout

/-! Finite geometric budgets selected before the physical schedule.
The source-width bound may depend on the already chosen collar height;
only the later spatial room bound depends on that source width. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def runRecodingCollarHeight (M : ℕ+) (minimum central : ℕ) : ℕ :=
  (2 * (minimum + (M : ℕ)) + central + 1) * (M : ℕ)

def runRecodingRoomWidth (M : ℕ+) (rawCount portCount rawWidth sourceWidth laneGap margin : ℕ) : ℕ :=
  (rawCount + portCount + portCount + 1) *
    (sourceWidth + (M : ℕ) + max rawWidth sourceWidth + 2 * laneGap) + 2 * margin + 1

theorem runRecodingCollarHeight_spec (M : ℕ+) (minimum central : ℕ) :
    0 < runRecodingCollarHeight M minimum central ∧
      (M : ℕ) ∣ runRecodingCollarHeight M minimum central ∧
      2 * (minimum + (M : ℕ)) + central ≤ runRecodingCollarHeight M minimum central := by
  have h : 2 * (minimum + (M : ℕ)) + central + 1 ≤ runRecodingCollarHeight M minimum central := by
    simpa only [runRecodingCollarHeight, Nat.mul_one] using
      Nat.mul_le_mul_left (2 * (minimum + (M : ℕ)) + central + 1) M.pos
  exact ⟨by omega, dvd_mul_left _ _, by omega⟩

theorem runRecodingRoomWidth_positive (M : ℕ+) (rawCount portCount rawWidth sourceWidth laneGap margin : ℕ) :
    0 < runRecodingRoomWidth M rawCount portCount rawWidth sourceWidth laneGap margin := by
  unfold runRecodingRoomWidth
  omega

theorem runRecodingRoomWidth_dominates (M : ℕ+)
    (rawCount portCount rawWidth sourceWidth laneGap margin : ℕ)
    {actualRaw actualPort actualSource : ℕ}
    (hRaw : actualRaw ≤ rawCount) (hPort : actualPort ≤ portCount)
    (hSource : actualSource ≤ sourceWidth) :
    (actualRaw + actualPort + actualPort + 1) *
        (actualSource + (M : ℕ) + max rawWidth actualSource + 2 * laneGap) + 2 * margin ≤
      runRecodingRoomWidth M rawCount portCount rawWidth sourceWidth laneGap margin := by
  unfold runRecodingRoomWidth
  have hCount : actualRaw + actualPort + actualPort + 1 ≤ rawCount + portCount + portCount + 1 := by omega
  have hPitch : actualSource + (M : ℕ) + max rawWidth actualSource + 2 * laneGap ≤
      sourceWidth + (M : ℕ) + max rawWidth sourceWidth + 2 * laneGap := by gcongr
  have h := Nat.add_le_add_right (Nat.mul_le_mul hCount hPitch) (2 * margin)
  omega

/-- Both late constants are selected before any schedule or physical
locations. This is a geometry theorem; no positive recoder is assumed. -/
theorem exists_uniform_actualRunRecodingGeometryBudget (M : ℕ+)
    (rawCount portCount rawWidth minimum central laneGap margin : ℕ)
    (sourceUpper : ℕ → ℕ) :
    ∃ H L : ℕ, 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < L ∧
      ∀ {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
        {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
        {kind : ι → DirectionalHoleKind movie}
        {bottom top length gap countBound maxWidth expansion a K : ℕ}
        (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)
        (R : ScheduledMovieRealization S) (C : Finset (PhysicalMovieEvent ι)),
      S.recodingHeight = H → C ∈ S.clusters → I.card ≤ rawCount →
      ∀ {g0 G upper bound : ℕ} {U : Finset (Site 4)}
        (T : LiteralMoviePorts M movie (S.recodingEmitFace C) upper bound (S.towardCollector C) U),
      bound ≤ portCount → upper ≤ sourceUpper H → U ⊆ R.runChannels →
      ∀ (V : ScheduledWaitingInventory P A I B movie g0 rawWidth G kind
        (S.recodingInterval C).lower S.recodingHeight),
      (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
      ∃ layout : T.RecodingLayout (S.recodingInterval C) (projectedLatticeBox A movie) V.active
          (fun q => projectedLatticeBox (B q) movie) minimum central laneGap margin,
        Disjoint layout.inputRegion
          (extrudedRegion movie (S.recodingInterval C).lower S.recodingHeight
            (V.active.biUnion fun q => (projectedLatticeBox (B q) movie).finsetCells)) := by
  let H := runRecodingCollarHeight M minimum central
  let L := runRecodingRoomWidth M rawCount portCount rawWidth (sourceUpper H) laneGap margin
  have hH := runRecodingCollarHeight_spec M minimum central
  refine ⟨H, L, hH.1, hH.2.1, runRecodingRoomWidth_positive M _ _ _ _ _ _, ?_⟩
  intro ι inst P A I B movie kind bottom top length gap countBound maxWidth expansion a K S R C
    hHeight hC hCount g0 G upper bound U T hPort hSourceUpper hSource V hWide
  refine ScheduledDirectionalMovie.exists_actualRunRecodingLayout R C hC (hHeight.symm ▸ hH.1)
    T hSource V minimum central laneGap margin ?_ ?_
  · intro j
    have hBudget := runRecodingRoomWidth_dominates M rawCount portCount rawWidth
      (sourceUpper H) laneGap margin hCount hPort hSourceUpper
    exact (Int.ofNat_le.mpr hBudget).trans (hWide (movie.succAbove j))
  · exact hHeight.symm ▸ hH.2.2

end ContinuousRectangleTilings
