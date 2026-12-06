import Theorems.RectangleTilingsProtectedRunUnaryGeometry
import Theorems.RectangleTilingsOrdinaryRecodingPhysicalReadback
import Theorems.RectangleTilingsEventRunWallAtlas
import Theorems.RectangleTilingsSharedEndpointHeldGeometry

/-! Local run sources inherit the clearances of their actual physical
enclosures against native columns, machine rooms, and occupied bank slots. -/
set_option autoImplicit false
set_option maxHeartbeats 8600000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray LiteralCohortTags
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))

theorem protectedRunBatch_nativeClearance (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (hb : b ∈ S.clusters) (hPark : 0 < S.recodingHeight) {g0 B0 G g : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval b).lower S.recodingHeight)
    (hBandPos : (S.band b).lower < (S.band b).upper)
    (hGeom : ∀ q ∈ I, DirectionalHoleAdmissible A (B q) movie M g0 B0 G (kind q)) (hG : 0 < g0)
    (hWidthG : (S.band b).width + bottom + top ≤ G) (hGap : g + expansion ≤ G)
    (hPair : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count)
    (q : ι) (hq : q ∈ V.active) :
    ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).orientedParkingClip p).footprint.SeparatedBy
      (projectedLatticeBox (B q) movie) (g : ℤ) := by
  let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let r := key.1.val
  have hAt : S.assign r = b :=
    (S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p |>.2.2
  have hWhich : r.val ≠ q := by
    intro he
    have hr : (kind r.val).isBaseRun = true := by
      rw [physicalRunAxis_kind r]
      rfl
    exact Bool.false_ne_true ((V.nonrun q hq).symm.trans (he ▸ hr))
  have hFace : if S.towardCollector b then (S.band b).upper = S.recodingEmitFace b
      else (S.band b).lower = S.recodingEmitFace b := by
    cases hd : S.towardCollector b <;> simp [recodingEmitFace, hd]
  have hQ := S.recodingActive_subset_eventExitColumns b hb hPark V (S.band b) hBandPos hFace hq
  have hEarly := (Finset.mem_filter.mp hQ).1
  have hMeet := ((mem_regularPhysicalMovieBandInventory I B movie kind (S.band b) q).mp hEarly).1.2
  have hPos := sub_pos.mp ((Int.natCast_pos.mpr hG).trans_le ((hGeom r.val r.property.1).minimum_width movie))
  have hSep := (Q r).packet.geometry.projected_separated_regular_in_band hPos
    (show (B q).MeetsMovieBand movie (S.band (S.assign r)) by simpa only [hAt] using hMeet)
    (show (S.band (S.assign r)).width + bottom + top ≤ G by rwa [hAt]) hGap
    (hPair r.property.1 (V.subset hq) hWhich)
  have hn := (S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p).2
  change (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox r.val) movie) at hn
  rw [W.physicalBox_eq_run r, hReserve r] at hn
  exact hSep.mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)

theorem protectedRunBatch_heldClearance (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    {events side width depth margin outerMargin reserveGap : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun q => projectedLatticeBox (W.physicalBox q) movie) side width depth margin outerMargin reserveGap)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count)
    (t : MovieEndpointTag M events) (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (G.room t)) :
    ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).orientedParkingClip p).footprint.SeparatedBy
      X (reserveGap : ℤ) := by
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let r := key.1.val
  have hn := (S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p).2
  have hSep := G.nested_room_avoids_original hX r.val r.property.1
  exact (hSep.symm).mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)

theorem protectedRunBatch_parkedClearance (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ}
    {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count)
    (u : τ) (hu : u ∈ keys) (n : Fin 3) (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (L.box (u, n))) :
    ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).orientedParkingClip p).footprint.SeparatedBy
      X (bankGap : ℤ) := by
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let r := key.1.val
  have hn := (S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p).2
  have hMem : Sum.inl r.val ∈ ScheduledMovieRealization.bankObstacleKeys I :=
    Finset.inl_mem_disjSum.mpr r.property.1
  have hSep := (L.clears_obstacles (u, n) hu (.inl r.val) hMem).mono_endpoints
    (fun j => ⟨(hX j).1, (hX j).2.2⟩)
  exact hSep.symm.mono_endpoints (fun j => ⟨(hn j).1, (hn j).2.2⟩)

end ContinuousRectangleTilings.ScheduledDirectionalMovie
