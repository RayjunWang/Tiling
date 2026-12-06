import Theorems.RectangleTilingsParkedCollectorArrivalReadback
import Theorems.RectangleTilingsNativeForeignClearance

/-! Protecting a real whole held room protects every actual bounded
physical box inside it. The original parked positions are unchanged and
no per-atom late separation is required within one protected room. -/

set_option autoImplicit false
noncomputable section
namespace ContinuousRectangleTilings

theorem CollectorSpatialCatalogue.obstacles_of_nested
    {ι κ β : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {clip : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {cutoff minimum pad rawBound oldBound guard : ℕ}
    (G : CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard)
    (K : Finset β) (boxes : β → HalfOpenLatticeBox 3) (owner : β → κ)
    (hOwner : ∀ p ∈ K, owner p ∈ J)
    (hNested : ∀ p ∈ K, (boxes p).IsNestedIn (obstacle (owner p))) :
    CollectorSpatialCatalogue M movie A I clip K boxes cutoff minimum pad rawBound oldBound guard := by
  refine ⟨G.nested, G.normal_positive, G.short_widths, G.short_walls, G.normal_walls, G.far, G.pair, ?_⟩
  intro p hp q hq
  exact ((G.physical p hp (owner q) (hOwner q hq)).symm.mono_endpoints
    (fun j => ⟨(hNested q hq j).1, (hNested q hq j).2.2⟩)).symm

end ContinuousRectangleTilings
