import Theorems.RectangleTilingsStationaryMachineColumns
import Theorems.RectangleTilingsNoClusterPeriodicFiller
import Theorems.RectangleTilingsActualFinalOutsidePhysical
import Theorems.RectangleTilingsMachineNativeColumns
import Theorems.RectangleTilingsSharedMovieEndpointGrid
import Theorems.RectangleTilingsRealizedParkedWaitingCell

/-! The isolated cap collar has the original full-height physical holes
and the exact held native columns of the shared endpoint array. -/
set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem noCluster_capPhysical_eq_active (hLength : 0 < length) (hEmpty : S.clusters = ∅) :
    S.finalPhysicalKeys = S.time.active := by
  have hActive : S.time.active = I := by
    apply Finset.Subset.antisymm S.time.active_subset
    intro p hp
    obtain ⟨_, hlo, hup⟩ := S.no_clusters_full_height hEmpty p hp
    have hTime := S.time.within
    have hLen : (0 : ℤ) < length := Int.ofNat_lt.mpr hLength
    exact (S.time.active_exact p hp S.time.lo le_rfl (by omega)).mp ⟨by omega, by omega⟩
  rw [hActive]
  ext p
  simp only [ScheduledDirectionalMovie.finalPhysicalKeys, Finset.mem_filter]
  exact ⟨And.left, fun hp => ⟨hp, (S.no_clusters_full_height hEmpty p hp).1,
    (S.no_clusters_full_height hEmpty p hp).2.2⟩⟩

/-- Give the positive unary processor its exact finite native registry, with
unchanged cap arrays and the original physical columns. -/
theorem noCluster_capNativeColumns
    {scale events side width depth margin outer guard g0 B0 Gclose minimum bound count : ℕ}
    (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
    (U0 : ArrayBoundary P movie scale) (hEmpty : S.clusters = ∅) (hLength : 0 < length)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMin : minimum ≤ g0) (hScale : minimum ≤ scale)
    (hBound : max B0 (scale * (M : ℕ)) ≤ bound) (hG : guard ≤ Gclose) (hOuter : guard ≤ outer)
    (hCount : I.card + U0.carriers.card ≤ count)
    (hPhys : ∀ p ∈ I, ∃ q ∈ J, O q = projectedLatticeBox (B p) movie)
    (hHeld : ∀ p ∈ U0.carriers, (arrayFootprint movie (U0.atom p) scale).IsNestedIn G.machine)
    (hHeldPair : (U0.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U0.atom p) scale).SeparatedBy (arrayFootprint movie (U0.atom q) scale) (guard : ℤ)) :
    let U := U0.waitingDual M
    let base := projectedLatticeBox A movie
    let Pk := S.finalPhysicalKeys
    let keys := Pk.disjSum U.carriers
    let box := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (U.atom p) scale)
    let combined := keys.biUnion (fun p => (box p).finsetCells)
    keys.card ≤ count ∧ combined = S.finalPhysicalBase ∪ U.footprintSupport ∧
    (∀ p ∈ keys, (box p).IsNestedIn base) ∧
    (∀ p ∈ keys, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ keys, ∀ j, ((box p).lower j = base.lower j ∨ (guard : ℤ) ≤ (box p).lower j - base.lower j) ∧
      ((box p).upper j = base.upper j ∨ (guard : ℤ) ≤ base.upper j - (box p).upper j)) ∧
    ((keys : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (guard : ℤ)) ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (S.finalPhysicalBase ∪ U.footprintSupport)) = 0 := by
  intro U base Pk keys box combined
  have hPk : Pk = S.time.active := noCluster_capPhysical_eq_active hLength hEmpty
  obtain ⟨hNest, hWidth, hWall, hPair⟩ := stationary_machine_geometry (S := S) hLength hGeom hSep
  have hPkCount : Pk.card ≤ I.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hMCount : Pk.card + U.carriers.card ≤ count := (Nat.add_le_add_right hPkCount _).trans hCount
  have hRoomWall (j : Fin 3) : base.lower j + (guard : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + (guard : ℤ) ≤ base.upper j := by
    have hw := G.wall j
    have hg : (guard : ℤ) ≤ outer := Int.ofNat_le.mpr hOuter
    change base.lower j + (outer : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + (outer : ℤ) ≤ base.upper j at hw
    exact ⟨by have := hw.1; omega, by have := hw.2; omega⟩
  have hOldRoom (p : ι) (hp : p ∈ Pk) : G.machine.SeparatedBy (projectedLatticeBox (B p) movie) (guard : ℤ) := by
    obtain ⟨q, hq, hr⟩ := hPhys p (Finset.mem_filter.mp hp).1
    exact hr ▸ G.originalAvoid q hq
  have hBounds (p : ι) (hp : p ∈ Pk) (j : Fin 3) :
      (minimum : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j ∧
      (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j ≤ (bound : ℤ) := by
    have h := hWidth p (hPk ▸ hp) j
    exact ⟨(Int.ofNat_le.mpr hMin).trans h.1, h.2.trans (Int.ofNat_le.mpr ((le_max_left _ _).trans hBound))⟩
  have hWall' (p : ι) (hp : p ∈ Pk) (j : Fin 3) :=
    hWall p (hPk ▸ hp) j
  obtain ⟨hc, he, hn, hw, hwalls, hs, hCharge⟩ := U.nativeColumns_with_unchangedPhysical M hM base G.machine
    Pk (fun p => projectedLatticeBox (B p) movie) minimum bound count guard hScale
    ((le_max_right _ _).trans hBound) (Int.natCast_nonneg guard) hMCount G.nested hRoomWall hHeld hHeldPair
    (fun p hp => hNest p (hPk ▸ hp)) hBounds
    (fun p hp j => ⟨(hWall' p hp j).1.imp_right ((Int.ofNat_le.mpr hG).trans ·),
      (hWall' p hp j).2.imp_right ((Int.ofNat_le.mpr hG).trans ·)⟩)
    (fun p hp q hq hpq => (hPair (hPk ▸ hp) (hPk ▸ hq) hpq).lower_gap (Int.ofNat_le.mpr hG)) hOldRoom
  have hPhysCharge : finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ S.finalPhysicalBase) = 0 := by
    unfold ScheduledDirectionalMovie.finalPhysicalBase
    rw [show S.finalPhysicalKeys = S.time.active from hPk]
    exact (W.stationary_machine_columns hLength (fun p hp => (hGeom p hp).nested) hZero).1
  exact ⟨hc, he, hn, hw, hwalls, hs, hCharge hPhysCharge⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
