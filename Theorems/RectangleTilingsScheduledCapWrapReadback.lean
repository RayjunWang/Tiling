import Theorems.RectangleTilingsScheduledMixedCapCollars

/-! Read the exact wrapped physical omission on each outer cap. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

namespace ContinuousRectangleTilings

/-- Use the original box for a regular physical owner and the entire
allocated reserve for a designated long base run. -/
noncomputable def scheduledMovieFootprintBox {ι β : Type}
    {I : Finset ι} {A : HalfOpenLatticeBox 4} {B : ι → HalfOpenLatticeBox 4}
    {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
    {assign : PhysicalRunIndex I kind → β} {band : β → EventInterval}
    {M bottom top expansion : ℕ}
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p)))
    (p : ι) : HalfOpenLatticeBox 4 := by
  classical
  exact if h : p ∈ I ∧ (kind p).isBaseRun = true then (pack ⟨p, h⟩).reserve else B p

/-- The positive cap's projected input denotes exactly the local slice
of the globally wrapped physical union. -/
theorem scheduledMovieFootprintBox_cap_readback
    {ι β : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (band : β → EventInterval) (M g0 B0 G bottom top expansion : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p)))
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hBands : ∀ p : PhysicalRunIndex I kind,
      A.lower movie + (bottom : ℤ) ≤ (band (assign p)).lower ∧
        (band (assign p)).upper ≤ A.upper movie - (top : ℤ))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hCap : if upper then height ≤ top else height ≤ bottom) :
    let start := if upper then A.upper movie - (height : ℤ) else A.lower movie
    let J := physicalCapInventory I A B movie upper
    let W := scheduledMovieFootprintBox pack
    let base := projectedLatticeBox A movie
    (I.biUnion (fun p => (W p).finsetCells)) ∩ extrudedRegion movie start height base.finsetCells =
      extrudedRegion movie start height (J.biUnion (fun p => (projectedLatticeBox (W p) movie).finsetCells)) := by
  classical
  intro start J W base
  have hNest (p : ι) (hp : p ∈ I) : (projectedLatticeBox (W p) movie).IsNestedIn base := by
    cases hr : (kind p).isBaseRun
    · intro j
      simp only [W, scheduledMovieFootprintBox, hr, Bool.false_eq_true, and_false, dite_false]
      exact (hGeom p hp).nested (movie.succAbove j)
    · have hh : W p = (pack ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      rw [hh]
      exact (pack ⟨p, hp, hr⟩).geometry.projected_nested
  have hTime (p : ι) (hp : p ∈ I) (z : ℤ)
      (hz : start ≤ z ∧ z < start + (height : ℤ)) :
      ((W p).lower movie ≤ z ∧ z < (W p).upper movie) ↔ p ∈ J := by
    have hz' : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
        else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ) := by
      cases upper
      · simpa only [start, Bool.false_eq_true, if_false] using hz
      · simpa only [start, if_true, sub_add_cancel] using hz
    rw [mem_physicalCapInventory, and_iff_right hp]
    cases hr : (kind p).isBaseRun
    · have hh : W p = B p := by simp [W, scheduledMovieFootprintBox, hr]
      rw [hh]
      exact (hGeom p hp).cap_active_iff upper height hHeight z hz'
    · have hh : W p = (pack ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      rw [hh]
      exact (pack ⟨p, hp, hr⟩).cap_active_iff (hGeom p hp) (hBands _) upper height hHeight hCap z hz'
  have hBox (p : ι) (u : Site 4) :
      u ∈ (W p).finsetCells ↔
        ((W p).lower movie ≤ u movie ∧ u movie < (W p).upper movie) ∧
          movie.removeNth u ∈ (projectedLatticeBox (W p) movie).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
    · rintro ⟨h, hProj⟩ j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact h
      · exact hProj k
  ext u
  simp only [Finset.mem_inter, Finset.mem_biUnion, mem_extrudedRegion, hBox]
  constructor
  · rintro ⟨⟨p, hp, hMovie, hBase⟩, hl, hu, _⟩
    exact ⟨hl, hu, p, (hTime p hp (u movie) ⟨hl, hu⟩).mp hMovie, hBase⟩
  · rintro ⟨hl, hu, p, hp, hBase⟩
    have hpI := ((mem_physicalCapInventory I A B movie upper p).mp hp).1
    exact ⟨⟨p, hpI, (hTime p hpI (u movie) ⟨hl, hu⟩).mpr hp, hBase⟩,
      hl, hu, (hNest p hpI).finsetCells_subset hBase⟩

noncomputable def scheduledMoviePhysicalBox {P : Finset (Box 4)} {ι β : Type}
    {I : Finset ι} {A : HalfOpenLatticeBox 4} {B : ι → HalfOpenLatticeBox 4}
    {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
    {assign : PhysicalRunIndex I kind → β} {band : β → EventInterval}
    {M bottom top expansion a K : ℕ}
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top expansion a K (band (assign p)))
    (p : ι) : HalfOpenLatticeBox 4 := by
  classical
  exact if h : p ∈ I ∧ (kind p).isBaseRun = true then (pack ⟨p, h⟩).reserve else B p

/-- The positive cap's projected input denotes exactly the local slice
of the globally wrapped physical union. -/
theorem scheduledMoviePhysicalBox_cap_readback
    {P : Finset (Box 4)} {ι β : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (band : β → EventInterval) (M g0 B0 G bottom top expansion a K : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top expansion a K (band (assign p)))
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hBands : ∀ p : PhysicalRunIndex I kind,
      A.lower movie + (bottom : ℤ) ≤ (band (assign p)).lower ∧
        (band (assign p)).upper ≤ A.upper movie - (top : ℤ))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hCap : if upper then height ≤ top else height ≤ bottom) :
    let start := if upper then A.upper movie - (height : ℤ) else A.lower movie
    let J := physicalCapInventory I A B movie upper
    let W := scheduledMoviePhysicalBox pack
    let base := projectedLatticeBox A movie
    (I.biUnion (fun p => (W p).finsetCells)) ∩ extrudedRegion movie start height base.finsetCells =
      extrudedRegion movie start height (J.biUnion (fun p => (projectedLatticeBox (W p) movie).finsetCells)) := by
  exact scheduledMovieFootprintBox_cap_readback I A B movie kind assign band M g0 B0 G bottom top expansion
    (fun p => (pack p).toRunFootprint) hGeom hBands upper height hHeight hCap

end ContinuousRectangleTilings
