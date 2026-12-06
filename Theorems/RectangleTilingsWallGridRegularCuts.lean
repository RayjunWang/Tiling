import Theorems.RectangleTilingsSharedWindowPlaneGrid
import Theorems.RectangleTilingsCollectorRegularPrimitives

/-! A wall-trimmed grid based at the literal lower wall refines the
clipped regular grid of every positive dividing mesh.  The upper wall
keeps its arbitrary residue.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem RegularCutAt.of_wallTrimmedGridCuts {d C fine : ℕ}
    (B : HalfOpenLatticeBox d) (j : Fin d) (x : ℤ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hSpan : (C : ℤ) ≤ B.upper j - B.lower j)
    (hx : x ∈ wallTrimmedGridCuts (B.lower j) (B.upper j) (B.lower j) fine) :
    RegularCutAt B C j x := by
  let N := regularBoxWidth B j
  have hN : (N : ℤ) = B.upper j - B.lower j :=
    Int.toNat_of_nonneg (by have hn := Int.natCast_nonneg C; omega)
  have hCN : C ≤ N := by
    apply Int.ofNat_le.mp
    rw [hN]
    exact hSpan
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨0, Nat.zero_le _, (regularIntervalCut_start _ _ _ hC hCN).symm⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · refine ⟨N / C, le_rfl, ?_⟩
    rw [regularIntervalCut_end, hN]
    ring
  obtain ⟨hBounds, hPhase⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hBounds
  have hCF : (C : ℤ) ≤ fine := Int.ofNat_le.mpr (Nat.le_of_dvd hFine hDiv)
  apply regularIntervalCut_exists_of_phase (B.lower j) x N C hC
    (hPhase.of_dvd (Int.natCast_dvd_natCast.mpr hDiv))
  · have hn := Int.natCast_nonneg fine
    omega
  · rw [hN]
    omega

theorem HasRegularEndpoints.of_wallTrimmedGridCuts {d C fine : ℕ}
    (B R : HalfOpenLatticeBox d) (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hSpan : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hCuts : ∀ j, R.lower j ∈ wallTrimmedGridCuts (B.lower j) (B.upper j) (B.lower j) fine ∧
      R.upper j ∈ wallTrimmedGridCuts (B.lower j) (B.upper j) (B.lower j) fine) :
    HasRegularEndpoints B C R := by
  apply HasRegularEndpoints.of_cutAt
  · intro j
    exact RegularCutAt.of_wallTrimmedGridCuts B j _ hC hFine hDiv (hSpan j) (hCuts j).1
  · intro j
    exact RegularCutAt.of_wallTrimmedGridCuts B j _ hC hFine hDiv (hSpan j) (hCuts j).2

end ContinuousRectangleTilings
