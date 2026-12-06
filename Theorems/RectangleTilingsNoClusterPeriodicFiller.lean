import Theorems.RectangleTilingsScheduledDirectionalMovie
import Theorems.RectangleTilingsDirectionalStationarySlab
import Theorems.RectangleTilingsSpanningDirectionalFiller

/-! Complete filling when the literal schedule has no event and the whole movie is periodic. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem ScheduledDirectionalMovie.no_clusters_full_height
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)
    (hEmpty : S.clusters = ∅) (p : ι) (hp : p ∈ I) :
    (kind p).isBaseRun = false ∧ (B p).lower movie = A.lower movie ∧ (B p).upper movie = A.upper movie := by
  have hKind : (kind p).isBaseRun = false := by
    cases hr : (kind p).isBaseRun
    · rfl
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have hm := List.mem_toFinset.mpr (S.assigned r)
      rw [S.order_cover, hEmpty] at hm
      exact (Finset.notMem_empty _ hm).elim
  refine ⟨hKind, ?_, ?_⟩
  · by_contra hn
    obtain ⟨c, hc, _, _, _⟩ := (S.regular_events p hp hKind).1 hn
    exact Finset.notMem_empty _ (hEmpty ▸ hc)
  · by_contra hn
    obtain ⟨c, hc, _, _, _⟩ := (S.regular_events p hp hKind).2 hn
    exact Finset.notMem_empty _ (hEmpty ▸ hc)

/-- If there is no actual event anywhere, every literal hole crosses
the whole movie. A period-divisible ambient height can then be tiled
directly from the genuine projected filler, with zero source ports. -/
theorem TwoAxisCondition.exists_uniform_noClusterPeriodicFiller_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ countBound B0 : ℕ,
    ∃ G L : ℕ, minimum ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
      {bottom top length gap maxWidth expansion a K : ℕ}
      (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K),
    let H := (A.upper movie - A.lower movie).toNat
    S.clusters = ∅ → I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (M : ℕ) ∣ H → finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    FiniteRegionTiling P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_uniform_stationaryDirectionalSlab_four movie
  refine ⟨D, hD, fun M hM hMD => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hMD
  refine ⟨minimum, hMinimum, fun countBound B0 => ?_⟩
  obtain ⟨G, L, hG, hL, fill⟩ := init countBound B0
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι _ A I B kind bottom top length gap maxWidth expansion a K S H empty hCount hWide hGeom hApart hPeriod hZero
  have hA : (0 : ℤ) < A.upper movie - A.lower movie :=
    (Int.natCast_pos.mpr hL).trans_le (hWide movie)
  have hHeight : (H : ℤ) = A.upper movie - A.lower movie := Int.toNat_of_nonneg hA.le
  have hH : 0 < H := Int.natCast_pos.mp (hHeight.symm ▸ hA)
  have hEnd : A.lower movie + (H : ℤ) = A.upper movie := by omega
  have hNative (p : ι) (hp : p ∈ I) := S.no_clusters_full_height empty p hp
  have ht := fill A I I B kind hCount (Finset.Subset.refl I) (fun j _ => hWide j) hGeom hApart hZero
    (A.lower movie) H hH hPeriod le_rfl hEnd.le
    (fun p hp => (hNative p hp).1)
    (fun p hp z hz hZ => iff_of_true ⟨(hNative p hp).2.1.symm ▸ hz,
      (hNative p hp).2.2.symm ▸ (hEnd ▸ hZ)⟩ hp)
  have hFull : extrudedRegion movie (A.lower movie) H (projectedLatticeBox A movie).finsetCells = A.finsetCells := by
    rw [extrudedRegion_box]
    apply congrArg HalfOpenLatticeBox.finsetCells
    exact extrudedBox_projected_eq_of_normal_endpoints A movie (A.lower movie) H rfl hEnd.symm
  rwa [hFull, Finset.inter_eq_left.mpr Finset.sdiff_subset] at ht

end ContinuousRectangleTilings
