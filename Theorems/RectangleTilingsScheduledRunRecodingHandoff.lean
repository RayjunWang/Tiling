import Theorems.RectangleTilingsLiteralRunRecodingLayout
import Theorems.RectangleTilingsRunRecodingSourceJoin
import Theorems.RectangleTilingsScheduledRecodingIntervals
import Theorems.RectangleTilingsRefineStageReserves

/-! Actual adjacent-window source readback and positive restoration
after chronological stages have been joined. The recoder inside each
window remains an explicit positive phase-filler interface. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem sourceClip_at_recodingWindow (b : Finset (PhysicalMovieEvent ι)) {upper bound : ℕ}
    {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (if S.towardCollector b then (S.band b).upper else (S.band b).lower)
      upper bound (S.towardCollector b) U) (p : Fin T.count) :
    if S.towardCollector b then
      (T.asPeriodicMovieClip p).start + ((T.asPeriodicMovieClip p).width : ℤ) = (S.recodingInterval b).lower
    else (T.asPeriodicMovieClip p).start = (S.recodingInterval b).upper := by
  have h := T.asPeriodicMovieClip_endpoints p
  by_cases hd : S.towardCollector b = true
  · simp only [if_pos hd] at h ⊢
    change (T.asPeriodicMovieClip p).start + (T.movieWidth p : ℤ) = _
    rw [h]
    simp only [recodingInterval, EventInterval.recodingWindow, if_pos hd]
    ring
  · simp only [if_neg hd] at h ⊢
    simpa only [recodingInterval, EventInterval.recodingWindow, if_neg hd] using h

end ScheduledDirectionalMovie

namespace ProjectedArray.LiteralMoviePorts.RecodingLayout

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} {S : LiteralMoviePorts M movie face upper countBound forward U}
    {W : EventInterval} {base : HalfOpenLatticeBox 3} {κ : Type}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}

/-- The whole raw source region and all complementary inside inputs
are positively tileable. Source-source disjointness is the actual
literal port disjointness, with no extra clearance assumption. -/
theorem exists_uniform_positive_sourceInputs {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ sourceMinimum : ℕ, 0 < sourceMinimum ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
        {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
        (S : LiteralMoviePorts M movie face upper countBound forward U)
        (W : EventInterval) (base : HalfOpenLatticeBox 3) {κ : Type}
        (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (minimum central gap margin : ℕ)
        (L : RecodingLayout S W base J obstacle minimum central gap margin),
      (∀ p, if forward then
        (S.asPeriodicMovieClip p).start + ((S.asPeriodicMovieClip p).width : ℤ) = W.lower
        else (S.asPeriodicMovieClip p).start = W.upper) →
      (∀ p j, j ≠ (S.asPeriodicMovieClip p).normal →
        (sourceMinimum : ℤ) ≤ (S.asPeriodicMovieClip p).footprint.upper j - (S.asPeriodicMovieClip p).footprint.lower j) →
      FiniteRegionTiling P (U ∪ L.inputRegion) := by
  obtain ⟨sourceMinimum, hMin, fill⟩ := PeriodicMovieClip.exists_uniform_positive_recodingSourceJoin hP movie
  refine ⟨sourceMinimum, hMin, ?_⟩
  intro M hM face upper countBound forward U S W base κ J obstacle minimum central gap margin L hFace hWidths
  let tile (p : Fin S.count) := (S.asPeriodicMovieClip p).movieCells ∪ (L.inputClip p).movieCells
  have hProjection (p : Fin S.count) (x : Site 4) (hx : x ∈ tile p) :
      movie.removeNth x ∈ (S.footprint p).finsetCells := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
    · exact ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
  have hPositive : FiniteRegionTiling P (Finset.univ.biUnion tile) := by
    apply FiniteRegionTiling.biUnion
    · intro p _ q _ hpq
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp (S.footprints_pairwiseDisjoint hpq) (hProjection p x hx) (hProjection q x hy)
    · intro p _
      exact fill M hM (S.asPeriodicMovieClip p) W forward (L.before p) (hFace p)
        (L.source_complement p) (hWidths p)
  have hRead : Finset.univ.biUnion tile =
      (Finset.univ.biUnion fun p => (S.asPeriodicMovieClip p).movieCells) ∪ L.inputRegion := by
    ext x
    simp only [tile, inputRegion, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, (hx | hx)⟩
      · exact Or.inl ⟨p, hp, hx⟩
      · exact Or.inr ⟨p, hp, hx⟩
    · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
      · exact ⟨p, hp, Or.inl hx⟩
      · exact ⟨p, hp, Or.inr hx⟩
  have hExact : Finset.univ.biUnion tile = U ∪ L.inputRegion := hRead.trans
    (congrArg (fun V : Finset (Site 4) => V ∪ L.inputRegion) S.asPeriodicMovieClip_cover)
  exact hExact ▸ hPositive

/-- Apply the literal positive source joins only after all intersected
chronological cells are composed; retained parked output and physical
reserves can be included in `keep`. -/
theorem restore_sourceInputs {P : Finset (Box 4)} {scale : ℕ}
    {input output : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    (L : RecodingLayout S W base J obstacle minimum central gap margin)
    (keep : Finset (Site 4))
    (H : PositiveArrayStage base.finsetCells input output (keep ∪ (U ∪ L.inputRegion)) start height)
    (hKeep : Disjoint keep (U ∪ L.inputRegion))
    (hJoin : FiniteRegionTiling P (U ∪ L.inputRegion)) :
    PositiveArrayStage base.finsetCells input output keep start height :=
  H.restoreReserve hKeep hJoin

end ProjectedArray.LiteralMoviePorts.RecodingLayout
end ContinuousRectangleTilings
