import Theorems.RectangleTilingsRecodingSourceClearance
import Theorems.RectangleTilingsRealizedMovieRestoration

/-! Construct the recoding layout around the actual stationary raw
inventory and the actual realized source-channel family. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem runChannels_subset_ambient (R : ScheduledMovieRealization S) : R.runChannels ⊆ A.finsetCells := by
  intro x hx
  obtain ⟨r, _, hx⟩ := Finset.mem_biUnion.mp hx
  exact (R.packet r).geometry.in_ambient.finsetCells_subset
    ((R.packet r).footprint (Finset.mem_union_right _ hx))

end ScheduledMovieRealization

namespace ProjectedArray.LiteralMoviePorts

theorem footprints_nested_of_source_subset {M : ℕ+} {movie : Fin 4} {face : ℤ}
    {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper bound forward U) (A : HalfOpenLatticeBox 4)
    (hInside : U ⊆ A.finsetCells) : ∀ p, (T.footprint p).IsNestedIn (projectedLatticeBox A movie) := by
  intro p
  have hPositive (j : Fin 4) : (T.box p).lower j < (T.box p).upper j := by
    by_cases hj : j = T.normal p
    · subst j
      exact T.normal_pos p
    · exact sub_pos.mp (T.transverse p j hj).1
  have hSubset : (T.box p).finsetCells ⊆ A.finsetCells := by
    intro x hx
    have hU : x ∈ Finset.univ.biUnion (fun p => (T.box p).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hx⟩
    exact hInside (T.cover ▸ hU)
  have hBounds := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive hSubset
  intro j
  exact ⟨(hBounds (movie.succAbove j)).1, (hPositive (movie.succAbove j)).le,
    (hBounds (movie.succAbove j)).2⟩

end ProjectedArray.LiteralMoviePorts

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem exists_actualRunRecodingLayout (R : ScheduledMovieRealization S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) (hHeight : 0 < S.recodingHeight)
    {g0 B0 G upper bound : ℕ} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (S.recodingEmitFace C) upper bound (S.towardCollector C) U)
    (hSource : U ⊆ R.runChannels)
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind
      (S.recodingInterval C).lower S.recodingHeight)
    (minimum central laneGap margin : ℕ)
    (hRoom : ∀ j,
      ((((I.card + bound + bound + 1) *
          (upper + (M : ℕ) + max B0 upper + 2 * laneGap) + 2 * margin : ℕ)) : ℤ) ≤
        (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hTime : 2 * (minimum + (M : ℕ)) + central ≤ S.recodingHeight) :
    ∃ L : T.RecodingLayout (S.recodingInterval C) (projectedLatticeBox A movie) V.active
        (fun q => projectedLatticeBox (B q) movie) minimum central laneGap margin,
      Disjoint L.inputRegion
        (extrudedRegion movie (S.recodingInterval C).lower S.recodingHeight
          (V.active.biUnion fun q => (projectedLatticeBox (B q) movie).finsetCells)) := by
  have hInside := T.footprints_nested_of_source_subset A (hSource.trans R.runChannels_subset_ambient)
  have hSmall (q : ι) (hq : q ∈ V.active) : ∃ n : Fin 3, ∀ j ≠ n,
      (projectedLatticeBox (B q) movie).upper j - (projectedLatticeBox (B q) movie).lower j ≤ (B0 : ℤ) :=
    ⟨0, fun j _ => (V.width q hq j).2⟩
  have hRoom' (j : Fin 3) :
      ((((V.active.card + bound + bound + 1) *
          (upper + (M : ℕ) + max B0 upper + 2 * laneGap) + 2 * margin : ℕ)) : ℤ) ≤
        (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j := by
    have hc := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right V.count_le bound) bound) 1
    exact (Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)).trans (hRoom j)
  obtain ⟨L⟩ := T.exists_recodingLayout (S.recodingInterval C) (projectedLatticeBox A movie)
    V.active (fun q => projectedLatticeBox (B q) movie) B0 minimum central laneGap margin
    hInside hSmall hRoom' (by simpa only [S.recodingInterval_width C] using hTime)
  refine ⟨L, S.recoding_inputRegion_disjoint_stationary C hC hHeight T V ?_ L⟩
  exact R.runChannels_disjoint_rawPhysical.symm.mono_left hSource

end ScheduledDirectionalMovie
end ContinuousRectangleTilings
