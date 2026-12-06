import Theorems.RectangleTilingsCapRunReadback

/-! Base geometry shared by complete runs in either orientation. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

structure ScheduledRunFootprint (A B : HalfOpenLatticeBox 4) (movie normal : Fin 4)
    (M bottom top expansion : ℕ) (band : EventInterval) where
  reserve : HalfOpenLatticeBox 4
  geometry : ScheduledRunReserve A B reserve movie normal bottom top expansion band
  periodic_base : ∀ j ≠ movie, (M : ℤ) ∣ reserve.upper j - reserve.lower j

def ScheduledRunPacket.toRunFootprint {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion a K band) :
    ScheduledRunFootprint A B movie normal M bottom top expansion band :=
  ⟨R.reserve, R.geometry, R.periodic_base⟩

namespace ScheduledRunFootprint

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {M bottom top expansion : ℕ} {band : EventInterval}
  (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)

theorem projected_neutral (hP : TwoAxisCondition P) (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ M) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox R.reserve movie).finsetCells = 0 := by
  have hSides (X : Box 3) (hX : X ∈ deleteAxisPalette P movie) (j : Fin 3) : (X j : ℕ) ∣ M := by
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    exact hM Y hY (movie.succAbove j)
  exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides
    (projectedLatticeBox R.reserve movie)
    (fun j => (R.geometry.in_ambient (movie.succAbove j)).2.1) 0
    (R.periodic_base (movie.succAbove 0) (Fin.succAbove_ne _ _))

theorem cap_active_iff {g0 B0 G : ℕ} {kind : DirectionalHoleKind movie}
    (hB : DirectionalHoleAdmissible A B movie M g0 B0 G kind)
    (hBand : A.lower movie + (bottom : ℤ) ≤ band.lower ∧ band.upper ≤ A.upper movie - (top : ℤ))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hCap : if upper then height ≤ top else height ≤ bottom) (z : ℤ)
    (hz : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) :
    (R.reserve.lower movie ≤ z ∧ z < R.reserve.upper movie) ↔
      (if upper then B.upper movie = A.upper movie else B.lower movie = A.lower movie) := by
  have hPhysical := hB.cap_active_iff upper height hHeight z hz
  refine ⟨?_, fun h => ?_⟩
  · intro h
    cases upper
    · by_contra hn
      change B.lower movie ≠ A.lower movie at hn
      have he := R.geometry.movie_window.1
      rw [directionalRunWindowLower, if_neg hn] at he
      simp only [Bool.false_eq_true, if_false] at hCap hz
      have hCap' : (height : ℤ) ≤ bottom := Int.ofNat_le.mpr hCap
      omega
    · by_contra hn
      change B.upper movie ≠ A.upper movie at hn
      have he := R.geometry.movie_window.2
      rw [directionalRunWindowUpper, if_neg hn] at he
      simp only [if_true] at hCap hz
      have hCap' : (height : ℤ) ≤ top := Int.ofNat_le.mpr hCap
      omega
  · obtain ⟨hl, hh⟩ := hPhysical.mpr h
    have hN := R.geometry.contains_hole movie
    exact ⟨hN.1.trans hl, hh.trans_le hN.2.2⟩

end ScheduledRunFootprint

end ContinuousRectangleTilings
