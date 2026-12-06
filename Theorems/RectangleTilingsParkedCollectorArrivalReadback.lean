import Theorems.RectangleTilingsParkedCollectorSpatialCatalogue
import Theorems.RectangleTilingsBackwardUnaryParkingCharge

/-! Move spatial catalogue readback to the actual original unary source
keys and charged arrival bridges. Only footprint and phase are used, so the
true per-port complementary movie widths and timestamps remain unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem CollectorSpatialCatalogue.pullback
    {ι σ κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {clip : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {cutoff minimum pad rawBound oldBound guard : ℕ}
    (G : CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard)
    (K : Finset σ) (key : σ → ι) (hKey : ∀ p ∈ K, key p ∈ I)
    (hInjective : Set.InjOn key (K : Set σ)) :
    CollectorSpatialCatalogue M movie A K (clip ∘ key) J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨fun p hp => G.nested _ (hKey p hp), fun p hp => G.normal_positive _ (hKey p hp),
    fun p hp j hj => G.short_widths _ (hKey p hp) j hj,
    fun p hp j hj => G.short_walls _ (hKey p hp) j hj,
    fun p hp => G.normal_walls _ (hKey p hp), fun p hp => G.far _ (hKey p hp), ?_,
    fun p hp q hq => G.physical _ (hKey p hp) q hq⟩
  intro p hp q hq hne
  exact G.pair (hKey p hp) (hKey q hq) (fun h => hne (hInjective hp hq h))

theorem FixedRunParking.collector_arrivals_catalogue
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin cutoff minimum pad rawBound oldBound guard : ℕ}
    (R : FixedRunParking M movie A I source J obstacle gap margin)
    (G : CollectorSpatialCatalogue M movie A I R.parked J obstacle cutoff minimum pad rawBound oldBound guard)
    (Y : ↥I → StraightMovieBridge M movie)
    (hFoot : ∀ p, (Y p).outgoing.footprint = (R.parked p.val).footprint)
    (hPhase : ∀ p, (Y p).incoming.phaseGroup = (source p.val).phaseGroup ∨
      (Y p).outgoing.phaseGroup = (source p.val).phaseGroup) :
    CollectorSpatialCatalogue M movie A Finset.univ (fun p => (Y p).outgoing) J obstacle
      cutoff minimum pad rawBound oldBound guard := by
  have pulled := G.pullback (Finset.univ : Finset ↥I) Subtype.val (fun p _ => p.property)
    (fun _ _ _ _ h => Subtype.ext h)
  apply pulled.congr_clips (fun p _ => hFoot p)
  intro p _
  rcases hPhase p with h | h
  · exact congrArg Prod.fst h
  · exact congrArg Prod.fst h

theorem FixedRunParking.collector_phase_preserved
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie A I source J obstacle gap margin) (p : ι) (hp : p ∈ I) :
    (R.parked p).phaseGroup = (source p).phaseGroup :=
  PeriodicMovieClip.phaseGroup_congr_normal rfl (R.normalSupport p hp).1

end ContinuousRectangleTilings
