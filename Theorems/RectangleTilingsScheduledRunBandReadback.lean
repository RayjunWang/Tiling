import Theorems.RectangleTilingsEventRecodingSuffix
import Theorems.RectangleTilingsAllocatedDirectionalRuns

/-! Read the exact complete wrapper inventory on each allocated event band. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace ContinuousRectangleTilings

theorem ScheduledRunReserve.movie_active_iff_assignedBand {β : Type*}
    {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4} {bottom top expansion : ℕ}
    (ordered : List β) (band : β → EventInterval) (owner event : β)
    (R : ScheduledRunReserve A B W movie normal bottom top expansion (band owner))
    (hOwner : owner ∈ ordered) (hEvent : event ∈ ordered)
    (hOrdered : ordered.Pairwise fun c d => (band c).upper < (band d).lower)
    (hInterior : ∀ c ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band c).lower ∧
      (band c).upper ≤ A.upper movie - (top : ℤ))
    (z : ℤ) (hz : (band event).lower ≤ z ∧ z < (band event).upper) :
    (W.lower movie ≤ z ∧ z < W.upper movie) ↔ owner = event := by
  have hOwner' := hInterior owner hOwner
  have hEvent' := hInterior event hEvent
  constructor
  · intro hW
    by_contra hne
    rcases distinct_movieBand_order ordered band hOrdered hOwner hEvent hne with h | h
    · have hh := runBands_ordered A movie bottom top _ _ hOwner'.2 hEvent'.1 h hOwner'.1 hEvent'.2
      have hu := R.in_band.2
      have hl : runBandLower A movie bottom (band event) ≤ (band event).lower := by
        unfold runBandLower
        split
        · omega
        · exact le_rfl
      omega
    · have hh := runBands_ordered A movie bottom top _ _ hEvent'.2 hOwner'.1 h hEvent'.1 hOwner'.2
      have hl := R.in_band.1
      have hu : (band event).upper ≤ runBandUpper A movie top (band event) := by
        unfold runBandUpper
        split
        · omega
        · exact le_rfl
      omega
  · rintro rfl
    constructor
    · have h := R.movie_window.1
      unfold directionalRunWindowLower at h
      split at h <;> omega
    · have h := R.movie_window.2
      unfold directionalRunWindowUpper at h
      split at h <;> omega

/-- All complete wrapper cells on this band are the extrusion of the
actual projected wrappers assigned to it, even for cap-attached runs. -/
theorem scheduledRunFamily_eventBand_readback {ι β : Type*} [DecidableEq β]
    {A : HalfOpenLatticeBox 4} {movie : Fin 4} {bottom top expansion : ℕ}
    (I : Finset ι) (B W : ι → HalfOpenLatticeBox 4) (normal : ι → Fin 4)
    (ordered : List β) (band : β → EventInterval) (owner : ι → β) (event : β)
    (R : ∀ p ∈ I, ScheduledRunReserve A (B p) (W p) movie (normal p) bottom top expansion (band (owner p)))
    (hOwner : ∀ p ∈ I, owner p ∈ ordered) (hEvent : event ∈ ordered)
    (hOrdered : ordered.Pairwise fun c d => (band c).upper < (band d).lower)
    (hInterior : ∀ c ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band c).lower ∧
      (band c).upper ≤ A.upper movie - (top : ℤ)) :
    let start := (band event).lower
    let length := (band event).width
    let base := (projectedLatticeBox A movie).finsetCells
    (I.biUnion fun p => (W p).finsetCells) ∩ extrudedRegion movie start length base =
      extrudedRegion movie start length
        ((I.filter fun p => owner p = event).biUnion fun p => (projectedLatticeBox (W p) movie).finsetCells) := by
  classical
  intro start length base
  have hEnd : start + (length : ℤ) = (band event).upper := by
    have h := (band event).width_cast
    dsimp [start, length]
    omega
  have read (p : ι) (u : Site 4) : u ∈ (W p).finsetCells ↔
      ((W p).lower movie ≤ u movie ∧ u movie < (W p).upper movie) ∧
        movie.removeNth u ∈ (projectedLatticeBox (W p) movie).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
    · rintro ⟨h, hBase⟩ j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact h
      · exact hBase k
  ext u
  simp only [Finset.mem_inter, Finset.mem_biUnion, mem_extrudedRegion, Finset.mem_filter, hEnd, read]
  constructor
  · rintro ⟨⟨p, hp, hTime, hBase⟩, hl, hh, _⟩
    have hOwn := (R p hp).movie_active_iff_assignedBand ordered band (owner p) event (hOwner p hp)
      hEvent hOrdered hInterior (u movie) ⟨hl, hh⟩
    exact ⟨hl, hh, p, ⟨hp, hOwn.mp hTime⟩, hBase⟩
  · rintro ⟨hl, hh, p, ⟨hp, hOwn⟩, hBase⟩
    have ht := (R p hp).movie_active_iff_assignedBand ordered band (owner p) event (hOwner p hp)
      hEvent hOrdered hInterior (u movie) ⟨hl, hh⟩
    have hNest : (projectedLatticeBox (W p) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => (R p hp).in_ambient (movie.succAbove j)
    exact ⟨⟨p, hp, ht.mpr hOwn, hBase⟩, hl, hh, hNest.finsetCells_subset hBase⟩

end ContinuousRectangleTilings

