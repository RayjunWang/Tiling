import Theorems.RectangleTilingsActualOrdinaryBirthDriver
import Theorems.RectangleTilingsOrdinaryRecodingPhysicalReadback
import Theorems.RectangleTilingsActualUpperCapClock

/-! The attached ordinary birth exports the same original clips on the cap
parking face, clearing every actual native column of that recoding window. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray RectilinearNetworkSkeleton
open scoped Classical

variable {ι σ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem attachedRecoding_nativeClear (T : UpperCapRecodingWindow S)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false)
    (hWindow : T.window = S.recodingInterval c) (hFace : T.window.upper = (S.band c).lower)
    (hHeight : 0 < S.recodingHeight) (hBand : (S.band c).lower < (S.band c).upper)
    {g0 B0 G : ℕ} (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind T.window.lower S.recodingHeight)
    {events : ℕ} {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {endpoint : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    (Q : ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) (S.band c) true compartments endpoint
      mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard guard physical stationary boxes
      (parkedBandPorts (regularPhysicalMovieBandInventory I B movie kind (S.band c)) (S.band c).lower (S.band c).width
        (fun p => (S.band c).lower + (S.band c).upper - ((B p).lower movie + (((B p).upper movie - (B p).lower movie).toNat : ℤ)))
        (fun p => ((B p).upper movie - (B p).lower movie).toNat)) (fun p => projectedLatticeBox (B p) movie)) :
    let event : LiteralMoviePorts M movie T.window.upper (width + (M : ℕ)) sourceBound false Q.ports :=
      sources_castFace Q.sources hFace.symm
    ∀ p : Fin event.count, ∀ q ∈ V.active,
      (event.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (stationGuard : ℤ) := by
  intro event p q hq
  let U : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval c).lower S.recodingHeight :=
    (congrArg EventInterval.lower hWindow) ▸ V
  have inventory_cast_active {lo hi : ℤ} (h : lo = hi)
      (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind lo S.recodingHeight) :
      ((h ▸ V) : ScheduledWaitingInventory P A I B movie g0 B0 G kind hi S.recodingHeight).active = V.active := by
    subst hi
    rfl
  have hp : q ∈ U.active := by
    dsimp only [U]
    rwa [inventory_cast_active]
  have hEmit : if S.towardCollector c then (S.band c).upper = S.recodingEmitFace c else
      (S.band c).lower = S.recodingEmitFace c := by
    simp [hDir, ScheduledDirectionalMovie.recodingEmitFace]
  have hNative := S.recodingActive_subset_eventExitColumns c hc hHeight U (S.band c) hBand hEmit hp
  have hExit := Q.sourceExit p q (by simpa only [hDir, Bool.false_eq_true, if_false] using hNative)
  exact hExit

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth
