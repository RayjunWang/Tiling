import Theorems.RectangleTilingsNetworkGridPlacement
import Theorems.RectangleTilingsArrayCharge

/-!
# Period-neutral physical networks

A regular room and a straight corridor with a period-divisible
transverse side are positively tiled by the actual period bars.
Their disjoint assembly gives exact period charge zero.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem HalfOpenLatticeBox.exists_periodBarTiling (B : HalfOpenLatticeBox 3)
    (M : ℕ+) (axis : Fin 3) (hOrdered : ∀ j, B.lower j ≤ B.upper j)
    (hPeriod : (M : ℤ) ∣ B.upper axis - B.lower axis) :
    FiniteRegionTiling (periodPalette M) B.finsetCells := by
  let R : ↥(periodPalette M) := ⟨axisBar axis M, periodBar_mem M axis⟩
  obtain ⟨tiles, _, hD, hCover⟩ := exists_multipleGridTiling B R hOrdered (fun j => by
    by_cases hj : j = axis
    · subst j
      simpa only [R, axisBar_same] using hPeriod
    · simp only [R, axisBar_other hj]
      exact one_dvd _)
  exact ⟨tiles, hD, hCover⟩

namespace RectilinearNetworkSkeleton

variable {V E : Type} [Fintype V] [Fintype E] (S : RectilinearNetworkSkeleton V E)

theorem placed_arena_periodTiling (M : ℕ+) (T : ℕ) (hT : 0 < T) (hPeriod : (M : ℕ) ∣ T) :
    FiniteRegionTiling (periodPalette M) (S.place T hT).arena := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hDiv : (M : ℤ) ∣ 3 * (T : ℤ) := by
    exact_mod_cast dvd_mul_of_dvd_right hPeriod 3
  let L := S.place T hT
  change FiniteRegionTiling (periodPalette M) (Finset.univ.biUnion (fun c => (L.outerBox c).finsetCells))
  apply FiniteRegionTiling.biUnion
  · intro c _ e _ he
    exact L.outer_disjoint he
  · intro c _
    rcases c with v | e
    · have hWidth (j : Fin 3) : (L.room v).upper j - (L.room v).lower j = 3 * (T : ℤ) := by
        change (S.site v j * gridPitch T + 3 * (T : ℤ)) - S.site v j * gridPitch T = 3 * (T : ℤ)
        omega
      apply (L.room v).exists_periodBarTiling M 0
      · intro j
        have h := hWidth j
        omega
      · rw [hWidth]
        exact hDiv
    · obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ L.axis e := by
        by_cases h : L.axis e = 0
        · exact ⟨1, by rw [h]; decide⟩
        · exact ⟨0, Ne.symm h⟩
      apply (L.corridor e).exists_periodBarTiling M j
      · intro k
        obtain ⟨h₁, h₂, h₃⟩ := (L.corridorShell e).nested hT'.le k
        exact h₁.trans (h₂.trans h₃)
      · have hw : (L.corridor e).upper j - (L.corridor e).lower j = 3 * (T : ℤ) := by
          change (S.placedLink T e).upper j - (S.placedLink T e).lower j = _
          change j ≠ S.axis e at hj
          simp only [placedLink, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
            placedRoom, placedGridRoom]
          omega
        rwa [hw]

theorem placed_arena_periodCharge_zero (M : ℕ+) (T : ℕ) (hT : 0 < T) (hPeriod : (M : ℕ) ∣ T) :
    finiteRegionCharge (periodPalette M) (S.place T hT).arena = 0 :=
  (S.placed_arena_periodTiling M T hT hPeriod).charge_eq_zero

end RectilinearNetworkSkeleton

end ContinuousRectangleTilings

