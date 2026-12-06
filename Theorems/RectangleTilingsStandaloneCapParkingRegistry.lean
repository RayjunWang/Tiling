import Theorems.RectangleTilingsActualStandaloneCapPark
import Theorems.RectangleTilingsGuardedSharedRealizedUpperCap

/-! The actual standalone parking registry is the finite union of the original
physical holes and the original cap array, before any connector is moved. -/

set_option autoImplicit false
set_option maxHeartbeats 8900000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

theorem noCluster_originalParkingRegistry
    {ζ : Type} {events gridSide gridWidth gridDepth gridMargin gridOuter gridGap : ℕ}
    (J : Finset ζ) (O' : ζ → HalfOpenLatticeBox 3)
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O'
      gridSide gridWidth gridDepth gridMargin gridOuter gridGap)
    (none : S.clusters = ∅) (hLength : 0 < length)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (g0 B0 Gclose minimum bound count nativeGuard sourceGap : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMin : minimum ≤ g0) (hScale : minimum ≤ scale)
    (hBound : max B0 (scale * (M : ℕ)) ≤ bound)
    (hNativeG : nativeGuard ≤ Gclose) (hNativeOuter : nativeGuard ≤ gridOuter)
    (hNativeCount : I.card + Z.array.carriers.card ≤ count)
    (hPhys : ∀ p ∈ I, ∃ q ∈ J, O' q = projectedLatticeBox (B p) movie)
    (hHeld : ∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn G.machine)
    (hHeldPair : (Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (nativeGuard : ℤ))
    (hSourceHeld : ∀ p q, q ∈ Z.array.carriers →
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space)
    (hSourceGap : (sourceGap : ℤ) ≤ space) (hMachineGuard : nativeGuard ≤ gridGap) :
    let U := Z.array.waitingDual M
    let base := projectedLatticeBox A movie
    let Pk := S.finalPhysicalKeys
    let keys := Pk.disjSum U.carriers
    let box := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (U.atom p) scale)
    keys.card ≤ count ∧
    (∀ p ∈ keys, (box p).IsNestedIn base) ∧
    (∀ p ∈ keys, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ keys, ∀ j, ((box p).lower j = base.lower j ∨ (nativeGuard : ℤ) ≤ (box p).lower j - base.lower j) ∧
      ((box p).upper j = base.upper j ∨ (nativeGuard : ℤ) ≤ base.upper j - (box p).upper j)) ∧
    ((keys : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (nativeGuard : ℤ)) ∧
    (∀ p q, q ∈ keys → (Z.ports.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ)) ∧
    (keys.biUnion fun p => (box p).finsetCells) = S.finalPhysicalBase ∪ U.footprintSupport ∧
    Disjoint S.finalPhysicalBase U.footprintSupport ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (S.finalPhysicalBase ∪ U.footprintSupport)) = 0 := by
  intro U base Pk keys box
  -- The two uses of the grid only need a native-guard weakening of its actual geometry.
  let G' : SharedMovieEndpointGrid M events base J O' gridSide gridWidth gridDepth gridMargin gridOuter nativeGuard :=
    { G with originalAvoid := fun p hp => (G.originalAvoid p hp).lower_gap (Int.ofNat_le.mpr hMachineGuard) }
  obtain ⟨hK, hRead, hNest, hWidth, hWalls, hPair, hCharge⟩ :=
    W.noCluster_capNativeColumns J O' G' Z.array none hLength hM hGeom hSep hZero
      hMin hScale hBound hNativeG hNativeOuter hNativeCount hPhys hHeld hHeldPair
  have hSource (p : Fin Z.ports.count) (q : ι ⊕ ArrayCarrier P) (hq : q ∈ keys) :
      (Z.ports.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ) := by
    rcases q with q | q
    · have hq' : q ∈ I := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hq)).1
      exact (Z.oriented_clear_original_noCluster none p q hq').lower_gap hSourceGap
    · have hq' : q ∈ Z.array.carriers := Finset.inr_mem_disjSum.mp hq
      exact (hSourceHeld p q hq').lower_gap hSourceGap
  have hDis : Disjoint S.finalPhysicalBase U.footprintSupport := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hv
    have hg : (box (Sum.inl p)).SeparatedBy (box (Sum.inr q)) (nativeGuard : ℤ) :=
      hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq) (by simp)
    exact Finset.disjoint_left.mp (hg.disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  exact ⟨hK, hNest, hWidth, hWalls, hPair, hSource, hRead, hDis, hCharge⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
