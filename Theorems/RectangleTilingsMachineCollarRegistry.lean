import Theorems.RectangleTilingsGuardedMachineParkedFaces
import Theorems.RectangleTilingsLiteralMachineCenter

/-! The actual machine ports are separated from the native collar
registry and from the outside parked columns. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem FixedOutsideSplitArrayMachine.literal_port_footprints_nested
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale H middle : ℕ}
    {start : ℤ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R start H middle)
    {lu lb ru rb : ℕ}
    (F : LiteralMoviePorts M movie (start + (H : ℤ)) lu lb true X.forward)
    (B : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) ru rb false X.backward) :
    (∀ p, (F.orientedParkingClip p).footprint.IsNestedIn room) ∧
    (∀ p, (B.orientedParkingClip p).footprint.IsNestedIn room) :=
  ⟨F.footprint_nested_of_subset_slab room _ _ X.parts.birthStage.reserveSubset,
    B.footprint_nested_of_subset_slab room _ _ X.parts.deathStage.reserveSubset⟩

/-- Use individual immutable live-track footprints as native obstacles.
The machine's own room is reserved only on the exterior slabs. -/
theorem GuardedParkingFace.clears_collar_registry
    {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {cells : Finset (Site 4)}
    {S : LiteralMoviePorts M movie face upper countBound forward cells}
    {U : ArrayBoundary P movie scale} {minimum space : ℕ} {portGuard : ℤ}
    (hFace : GuardedParkingFace S U minimum space portGuard)
    (room : HalfOpenLatticeBox 3) (I : Finset ι) (old : ι → HalfOpenLatticeBox 3)
    (J : Finset κ) (parked : κ → PeriodicMovieClip M movie) (guard : ℤ)
    (hSource : ∀ p, (S.orientedParkingClip p).footprint.IsNestedIn room)
    (hTrack : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn room)
    (hOld : ∀ p ∈ I, room.SeparatedBy (old p) guard)
    (hParked : ∀ p ∈ J, room.SeparatedBy (parked p).footprint guard)
    (hOldParked : ∀ p ∈ J, ∀ q ∈ I, (parked p).footprint.SeparatedBy (old q) guard)
    (hGuard : guard ≤ (space : ℤ)) :
    let native := I.disjSum U.carriers
    let column := Sum.elim old (fun p => arrayFootprint movie (U.atom p) scale)
    let registry := native.disjSum J
    let obstacle := Sum.elim column (fun p => (parked p).footprint)
    (∀ p, ∀ q ∈ registry, (S.orientedParkingClip p).footprint.SeparatedBy (obstacle q) guard) ∧
    (∀ p ∈ J, ∀ q ∈ native, (parked p).footprint.SeparatedBy (column q) guard) := by
  intro native column registry obstacle
  constructor
  · rintro p ((q | q) | q) hq
    · exact (hOld q (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq))).subbox_left (hSource p)
    · exact (hFace.tracks p q (Finset.inr_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq))).lower_gap hGuard
    · exact (hParked q (Finset.inr_mem_disjSum.mp hq)).subbox_left (hSource p)
  · rintro p hp (q | q) hq
    · exact hOldParked p hp q (Finset.inl_mem_disjSum.mp hq)
    · exact ((hParked p hp).subbox_left (hTrack q (Finset.inr_mem_disjSum.mp hq))).symm

end ContinuousRectangleTilings.ProjectedArray
