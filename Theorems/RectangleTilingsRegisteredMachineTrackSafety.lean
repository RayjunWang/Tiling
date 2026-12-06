import Theorems.RectangleTilingsMachineOuterStreamCuts
import Theorems.RectangleTilingsMachineCollarRegistry

/-! Each actual machine array update takes place on its unchanged track.
The registered streams and original stationary holes miss those tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem literal_machine_middle_tracks
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {α β : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (hRoom : room.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hRoomPhysical : ∀ p ∈ S.time.active, Disjoint room.finsetCells (projectedLatticeBox (B p) movie).finsetCells)
    (hRoomLeft : ∀ p ∈ J, Disjoint room.finsetCells (YL p).outgoing.footprint.finsetCells)
    (hRoomRight : ∀ p ∈ E, Disjoint room.finsetCells (YR p).outgoing.footprint.finsetCells)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.time.lo + ((H + middle + H : ℕ) : ℤ) ≤ (XR p).outgoing.start)
    {minSource space : ℕ} {portGuard : ℤ}
    (hFaceL : GuardedParkingFace Sₗ X.parts.middleInput minSource space portGuard)
    (hFaceR : GuardedParkingFace Sᵣ X.parts.middleInput minSource space portGuard)
    (hParkedL : ∀ p q, q ∈ X.parts.middleInput.carriers →
      Disjoint (parkedL p).footprint.finsetCells (arrayFootprint movie (X.parts.middleInput.atom q) scale).finsetCells)
    (hParkedR : ∀ p q, q ∈ X.parts.middleInput.carriers →
      Disjoint (parkedR p).footprint.finsetCells (arrayFootprint movie (X.parts.middleInput.atom q) scale).finsetCells) :
    let base := (projectedLatticeBox A movie).finsetCells
    let U := X.parts.middleInput
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let world := W.wrappedPhysical ∪ streams
    U.footprintSupport ⊆ base ∧
    Disjoint world (extrudedRegion movie (S.time.lo + (H : ℤ)) middle U.footprintSupport) ∧
    (∀ p ∈ U.carriers, U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) := by
  intro base U channelL channelR streams world
  have hTracksRoom : U.footprintSupport ⊆ room.finsetCells := Finset.biUnion_subset.mpr
    (fun p hp => (X.parts.ordinaryMiddle.inputFits p hp).2)
  have hTracksBase := hTracksRoom.trans hRoom
  have hStep (p : ArrayCarrier P) (hp : p ∈ U.carriers) :
      U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle :=
    (X.parts.ordinaryMiddle.outputFits p hp).1
  refine ⟨hTracksBase, ?_, hStep⟩
  have hCast : S.time.lo + (H : ℤ) + (middle : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by push_cast; omega
  have hPhysical := (W.stationary_machine_columns hLen hRaw hZero).2 (S.time.lo + (H : ℤ)) middle
    (le_add_of_nonneg_right (Int.natCast_nonneg _)) hCast
  apply Finset.disjoint_left.mpr
  intro u hWorld hu
  obtain ⟨hStart, hEnd, ht⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
  obtain ⟨q, hq, hTrack⟩ := Finset.mem_biUnion.mp ht
  have hTrackRoom := hTracksRoom ht
  have hTrackBase := hTracksBase ht
  rcases Finset.mem_union.mp hWorld with hWrap | hStreams
  · have hSlab : u ∈ extrudedRegion movie (S.time.lo + (H : ℤ)) middle base :=
      (mem_extrudedRegion _ _ _ _ u).mpr ⟨hStart, hEnd, hTrackBase⟩
    have h := hPhysical ▸ Finset.mem_inter.mpr ⟨hWrap, hSlab⟩
    obtain ⟨p, hp, ht'⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ u).mp h).2.2
    exact Finset.disjoint_left.mp (hRoomPhysical p hp) hTrackRoom ht'
  · rcases Finset.mem_union.mp hStreams with hLeft | hRight
    · obtain ⟨p | p, hp, hCells⟩ := Finset.mem_biUnion.mp hLeft
      · have hp' := Finset.inl_mem_disjSum.mp hp
        rcases Finset.mem_union.mp hCells with hX | hY
        · have ht' := (((XL p).mem_cells_iff_interval u).mp hX).2.1.trans_le (hEarly p hp')
          omega
        · exact Finset.disjoint_left.mp (hRoomLeft p hp') hTrackRoom (((YL p).mem_cells_iff_interval u).mp hY).2.2
      · rcases Finset.mem_union.mp hCells with hX | hY
        · have hFoot := (((F.original p).mem_cells_iff_interval u).mp hX).2.2
          rw [F.original_footprint_cells p] at hFoot
          exact Finset.disjoint_left.mp ((hFaceL.tracks p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hFoot hTrack
        · have hFoot := (((F.bridge p).mem_cells_iff_interval u).mp hY).2.2
          exact Finset.disjoint_left.mp (hParkedL p q hq) ((F.footprint p) ▸ hFoot) hTrack
    · obtain ⟨p | p, hp, hCells⟩ := Finset.mem_biUnion.mp hRight
      · have hp' := Finset.inl_mem_disjSum.mp hp
        rcases Finset.mem_union.mp hCells with hX | hY
        · have ht' := (hLate p hp').trans (((XR p).mem_cells_iff_interval u).mp hX).1
          exact not_lt_of_ge ht' (hEnd.trans_le hCast)
        · exact Finset.disjoint_left.mp (hRoomRight p hp') hTrackRoom (((YR p).mem_cells_iff_interval u).mp hY).2.2
      · rcases Finset.mem_union.mp hCells with hX | hY
        · have hFoot := (((D.original p).mem_cells_iff_interval u).mp hX).2.2
          rw [D.original_footprint_cells p] at hFoot
          exact Finset.disjoint_left.mp ((hFaceR.tracks p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hFoot hTrack
        · have hFoot := (((D.bridge p).mem_cells_iff_interval u).mp hY).2.2
          exact Finset.disjoint_left.mp (hParkedR p q hq) ((D.footprint p) ▸ hFoot) hTrack

end ContinuousRectangleTilings.ScheduledMovieRealization
