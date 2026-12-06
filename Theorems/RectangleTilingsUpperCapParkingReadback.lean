import Theorems.RectangleTilingsRealizedUpperCapMachine
import Theorems.RectangleTilingsMachineEmitterUnaryGeometry
import Theorems.RectangleTilingsNoClusterCapNativeColumns

/-! The oriented upper-cap clips retain the actual wall, port, and old-array geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

/-- The reflected clips are the original cap outlets. Their normal sides may
touch one ambient wall, with the literal cap's guaranteed depth at that wall. -/
theorem oriented_parking_geometry (minimum minimumPort rawBound clearance parkingPad separation : ℕ)
    (hMinimum : minimum ≤ aperture) (hMinimumPort : minimumPort ≤ aperture)
    (hBound : aperture + (M : ℕ) ≤ rawBound) (hPad : minimum ≤ pad)
    (hContact : parkingPad + (M : ℕ) ≤ pad) (hClear : clearance ≤ pad)
    (hClearGuard : (clearance : ℤ) ≤ guard) (hSep : (separation : ℤ) ≤ guard)
    (hPositive : 0 < pad) :
    let base := projectedLatticeBox A movie
    let source := Z.ports.orientedParkingClip
    (∀ p, (source p).footprint.IsNestedIn base) ∧
    (∀ p j, (minimum : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) ∧
    (∀ p, let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (source p).footprint.upper j = base.upper j) →
      ((parkingPad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) ∧
    (∀ p j, j ≠ (source p).normal →
      (minimumPort : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (rawBound : ℤ)) ∧
    (∀ p j, j ≠ (source p).normal → base.lower j + (clearance : ℤ) ≤ (source p).footprint.lower j ∧
      (source p).footprint.upper j + (clearance : ℤ) ≤ base.upper j) ∧
    (∀ p, let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (clearance : ℤ) ≤ (source p).footprint.lower j - base.lower j) ∧
      ((source p).footprint.upper j = base.upper j ∨ (clearance : ℤ) ≤ base.upper j - (source p).footprint.upper j)) ∧
    (∀ p, let j := (source p).normal
      base.lower j < (source p).footprint.lower j ∨ (source p).footprint.upper j < base.upper j) ∧
    Pairwise (fun p q => (source p).footprint.SeparatedBy (source q).footprint (separation : ℤ)) := by
  intro base source
  have hN (p : Fin Z.ports.count) : movie.succAbove (source p).normal = Z.ports.normal p :=
    Z.ports.clipNormal_eq p
  have hInsideWalls (p : Fin Z.ports.count) :
      let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (pad : ℤ) ≤ (source p).footprint.lower j - base.lower j) ∧
      ((source p).footprint.upper j = base.upper j ∨ (pad : ℤ) ≤ base.upper j - (source p).footprint.upper j) :=
    Z.normal_wall p (source p).normal (hN p)
  have hFar (p : Fin Z.ports.count) : let j := (source p).normal
      (pad : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      ((pad : ℤ) ≤ (source p).footprint.lower j - base.lower j ∨ (pad : ℤ) ≤ base.upper j - (source p).footprint.upper j) :=
    Z.normal_far p (source p).normal (hN p)
  have hTrans (p : Fin Z.ports.count) (j : Fin 3) (hj : j ≠ (source p).normal) :
      base.lower j + (clearance : ℤ) ≤ (source p).footprint.lower j ∧
      (source p).footprint.upper j + (clearance : ℤ) ≤ base.upper j := by
    have hn : movie.succAbove j ≠ Z.ports.normal p := fun he =>
      hj (Fin.succAbove_right_injective (he.trans (hN p).symm))
    have ⟨hl, hu⟩ := Z.transverse_guard p j hn
    change base.lower j + guard ≤ (source p).footprint.lower j at hl
    change (source p).footprint.upper j + guard ≤ base.upper j at hu
    exact ⟨by omega, by omega⟩
  have hNest (p : Fin Z.ports.count) : (source p).footprint.IsNestedIn base := by
    intro j
    by_cases hj : j = (source p).normal
    · subst j
      obtain ⟨hl, hu⟩ := hInsideWalls p
      have hWidth := (hFar p).1
      have hPad' := Int.natCast_nonneg pad
      refine ⟨?_, by omega, ?_⟩
      · rcases hl with hl | hl <;> omega
      · rcases hu with hu | hu <;> omega
    · obtain ⟨hl, hu⟩ := hTrans p j hj
      have hClear' := Int.natCast_nonneg clearance
      exact ⟨by omega, (source p).ordered j, by omega⟩
  refine ⟨hNest, ?_, ?_, ?_, hTrans, ?_, ?_, ?_⟩
  · intro p j
    by_cases hj : j = (source p).normal
    · subst j
      exact (Int.ofNat_le.mpr hPad).trans (hFar p).1
    · exact (Int.ofNat_le.mpr hMinimum).trans
        (Z.ports.orientedParkingClip_short_lower aperture Z.port_width p j hj)
  · intro p
    dsimp only
    intro _
    exact (Int.ofNat_le.mpr hContact).trans (hFar p).1
  · intro p j hj
    exact ⟨(Int.ofNat_le.mpr hMinimumPort).trans
      (Z.ports.orientedParkingClip_short_lower aperture Z.port_width p j hj),
      (Z.ports.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound)⟩
  · intro p
    exact ⟨(hInsideWalls p).1.imp_right ((Int.ofNat_le.mpr hClear).trans ·),
      (hInsideWalls p).2.imp_right ((Int.ofNat_le.mpr hClear).trans ·)⟩
  · intro p
    have hp := Int.ofNat_lt.mpr hPositive
    exact (hFar p).2.imp (fun h => by omega) (fun h => by omega)
  · intro p q hpq
    exact (Z.port_pair hpq).lower_gap hSep

/-- When there are no event clusters every original physical key is
already recorded in the actual cap, with its native projection. -/
theorem oriented_clear_original_noCluster (none : S.clusters = ∅)
    (p : Fin Z.ports.count) (q : ι) (hq : q ∈ I) :
    (Z.ports.orientedParkingClip p).footprint.SeparatedBy (projectedLatticeBox (B q) movie) space := by
  obtain ⟨hKind, _, hUpper⟩ := S.no_clusters_full_height none q hq
  have hCap : q ∈ physicalCapInventory I A B movie true :=
    (mem_physicalCapInventory I A B movie true q).mpr ⟨hq, hUpper⟩
  have hOwner : (Sum.inl q : ι ⊕ ι) ∈ W.upperCapOwners :=
    Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hCap, hKind⟩)
  have hClear := Z.active_clear p (Sum.inl q) hOwner
  change (Z.ports.orientedParkingClip p).footprint.SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) space at hClear
  simpa only [W.physicalBox_eq_native q hKind] using hClear

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
