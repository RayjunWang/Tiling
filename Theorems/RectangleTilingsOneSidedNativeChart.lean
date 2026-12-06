import Theorems.RectangleTilingsWholeFingerNativeCharts

/-! Native prism charts need no padding into the incoming producer.
Their normal faces are closed because every local escape cell has the
same literal normal interval. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem exists_nativePrismChart
    (mesh : ℕ+) (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ)
    (hHeight : (mesh : ℕ) ≤ height) (hFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hClear : T.upper 0 + (mesh : ℤ) ≤ q 0 ∨ q 0 + (mesh : ℤ) + mesh ≤ T.lower 0)
    (hLive : ∀ v ∈ live mesh T q y, ∀ j,
      (mesh : ℤ) ≤ (primitive mesh T q y v).upper j - (primitive mesh T q y v).lower j) :
    ∃ A : ExteriorFatChart mesh (tailPrismCells start height (cells mesh T q y)),
      ∃ source target : Fin A.count, A.count ≤ 7 ∧
        A.cell source = tailPrismBox start height T ∧
        A.cell target = tailPrismBox start height (square mesh q) ∧ source ≠ target := by
  obtain ⟨n, C, adj, src, dst, hN, hSrc, hDst, hCover, hDisjoint, hWidth, _, hPaths, hFace, _⟩ :=
    exists_local_prism_chart_of_live_fat mesh mesh.pos T q y start height hHeight hFat hClear hLive
  let A : ExteriorFatChart mesh (tailPrismCells start height (cells mesh T q y)) :=
    ⟨n, C, src, hCover, hDisjoint, hWidth, fun v => (hPaths v).mono (fun u v h => hFace u v h)⟩
  refine ⟨A, src, dst, hN, hSrc, hDst, ?_⟩
  intro he
  have hEq := hSrc.symm.trans ((congrArg C he).trans hDst)
  have hl := congrArg (fun B : HalfOpenLatticeBox 3 => B.lower 1) hEq
  have hu := congrArg (fun B : HalfOpenLatticeBox 3 => B.upper 1) hEq
  change T.lower 0 = q 0 at hl
  change T.upper 0 = q 0 + (mesh : ℤ) at hu
  have hm := Int.natCast_pos.mpr mesh.pos
  rcases hClear with hc | hc <;> omega

theorem ExteriorFatChart.holeClear_in_sourcePrism
    {fat : ℤ} {U : Finset (Site 3)} (A : ExteriorFatChart fat U) (hFat : 0 < fat)
    (enclosure source old : HalfOpenLatticeBox 3) (mark : Fin A.count)
    (hInside : U ⊆ enclosure.finsetCells) (hCell : A.cell mark = source)
    (hNormal : source.lower 0 = enclosure.lower 0 ∧ source.upper 0 = enclosure.upper 0)
    (clear : ℕ)
    (hLower : old.lower 0 = source.lower 0 ∨ (clear : ℤ) ≤ old.lower 0 - source.lower 0)
    (hUpper : old.upper 0 = source.upper 0 ∨ (clear : ℤ) ≤ source.upper 0 - old.upper 0)
    (hLateral : ∀ j ≠ 0, (clear : ℤ) ≤ old.lower j - source.lower j ∧
      (clear : ℤ) ≤ source.upper j - old.upper j) : A.HoleClear clear mark old := by
  apply A.holeClear_of_ambient_margins hFat enclosure hInside clear mark old
  · intro j
    rw [hCell]
    by_cases hj : j = 0
    · subst j
      exact hLower.imp (fun he => ⟨he, hNormal.1⟩) id
    · exact Or.inr (hLateral j hj).1
  · intro j
    rw [hCell]
    by_cases hj : j = 0
    · subst j
      exact hUpper.imp (fun he => ⟨he, hNormal.2⟩) id
    · exact Or.inr (hLateral j hj).2

end ContinuousRectangleTilings
