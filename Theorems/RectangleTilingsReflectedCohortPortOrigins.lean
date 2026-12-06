import Theorems.RectangleTilingsLiteralCohortPortOrigins
import Theorems.RectangleTilingsProtectedArrayRowPorts

/-! The actual backward port keeps the same transverse branch and its reflected literal cut. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

theorem reflect_unique_origin
    {M : ℕ+} {movie : Fin 4} {top : ℤ} {upper bound : ℕ}
    {U : Finset (Site 4)} {κ : Type} (S : LiteralMoviePorts M movie top upper bound true U)
    (center : ℤ) (cut : κ → ℤ) (scope : κ → Finset (Site 3))
    (hOrigin : ∀ t, ∃! c, cut c ≤ (S.box t).lower movie ∧ (S.footprint t).finsetCells ⊆ scope c) :
    let R := S.reflect center
    ∀ t, ∃! c, (R.box t).upper movie ≤ center - cut c ∧ (R.footprint t).finsetCells ⊆ scope c := by
  intro R t
  have hBox : (R.box t).upper movie = center - (S.box t).lower movie := by
    simp [R, LiteralMoviePorts.reflect, HalfOpenLatticeBox.reflect]
  have hFoot : R.footprint t = S.footprint t :=
    projectedLatticeBox_reflect_movie (S.box t) movie center
  have eq (c : κ) :
      ((R.box t).upper movie ≤ center - cut c ∧ (R.footprint t).finsetCells ⊆ scope c) ↔
        (cut c ≤ (S.box t).lower movie ∧ (S.footprint t).finsetCells ⊆ scope c) := by
    rw [hBox, hFoot]
    exact and_congr_left' (sub_le_sub_iff_left center)
  obtain ⟨c, hc, hu⟩ := hOrigin t
  exact ⟨c, (eq c).mpr hc, fun q hq => hu q ((eq q).mp hq)⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
