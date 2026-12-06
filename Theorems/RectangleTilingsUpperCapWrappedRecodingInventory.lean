import Theorems.RectangleTilingsUpperCapRecodingInventory
import Theorems.RectangleTilingsRealizedOutsideWaitingReadback

/-! The stationary native inventory of the cap's actual recoding interval
has the same cells in the realized complete-run wrapper. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem stationaryInventory_wrapped_readback (R : UpperCapRecodingWindow S)
    (W : ScheduledMovieRealization S) {height minimum bound clearance : ℕ}
    (hHeight : R.window.lower + (height : ℤ) = R.window.upper)
    (V : ScheduledWaitingInventory P A I B movie minimum bound clearance kind R.window.lower S.recodingHeight) :
    extrudedRegion movie R.window.lower height
      (V.active.biUnion fun q => (projectedLatticeBox (B q) movie).finsetCells) =
    W.wrappedPhysical ∩ extrudedRegion movie R.window.lower height (projectedLatticeBox A movie).finsetCells := by
  have hWidth : height = S.recodingHeight := by
    have h := R.window.width_cast
    rw [R.width] at h
    omega
  rw [hWidth, V.reserve_readback]
  apply (W.wrappedPhysical_eventFreeGap_readback R.window.lower S.recodingHeight ?_ ?_).symm
  · rw [← hWidth, hHeight]
    exact R.inside
  · intro D hD
    rw [← hWidth, hHeight]
    exact R.window_clear D hD

end ContinuousRectangleTilings.UpperCapRecodingWindow
