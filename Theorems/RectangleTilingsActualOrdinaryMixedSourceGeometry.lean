import Theorems.RectangleTilingsActualOrdinaryBirthDriver
import Theorems.RectangleTilingsActualEventSourceParking
import Theorems.RectangleTilingsCombinedEventParkingSources
import Theorems.RectangleTilingsProtectedRunOrdinaryClearance

/-! Check the ordinary and run source geometry on the exact clips
supplied to the same timed unary parking window. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

structure StationaryUnaryBatchGeometry {M : ℕ+} {movie : Fin 4} {ν : Type}
    (base : HalfOpenLatticeBox 3) (source : ν → PeriodicMovieClip M movie)
    (minimum rawBound clearance pad minimumPort separation far : ℕ) : Prop where
  rod : ∀ p, StationaryUnaryRod base (source p) minimum rawBound clearance
  contact : ∀ p, (source p).footprint.NormalContactWidth base (source p).normal (pad + (M : ℕ))
  width : ∀ p j, j ≠ (source p).normal →
    (minimumPort : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j
  pair : Pairwise fun p q => (source p).footprint.SeparatedBy (source q).footprint (separation : ℤ)
  farEnd : ∀ p, let X := source p
    (far : ℤ) ≤ X.footprint.lower X.normal - base.lower X.normal ∨
      (far : ℤ) ≤ base.upper X.normal - X.footprint.upper X.normal

namespace LiteralMoviePorts

def castFaceDirection {M : ℕ+} {movie : Fin 4} {face face' : ℤ} {upper bound : ℕ}
    {forward forward' : Bool} {U : Finset (Site 4)}
    (A : LiteralMoviePorts M movie face upper bound forward U)
    (hFace : face = face') (hDirection : forward = forward') :
    LiteralMoviePorts M movie face' upper bound forward' U :=
  { A with
    on_face := fun p => by
      rw [← hDirection]
      exact (A.on_face p).trans hFace }

theorem castFaceDirection_orientedClip {M : ℕ+} {movie : Fin 4} {face face' : ℤ} {upper bound : ℕ}
    {forward forward' : Bool} {U : Finset (Site 4)}
    (A : LiteralMoviePorts M movie face upper bound forward U)
    (hFace : face = face') (hDirection : forward = forward') (p : Fin A.count) :
    (A.castFaceDirection hFace hDirection).orientedParkingClip p = A.orientedParkingClip p := by
  subst forward'
  rfl

theorem append_unaryBatchGeometry {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper n m : ℕ}
    {forward : Bool} {U V : Finset (Site 4)}
    (A : LiteralMoviePorts M movie face upper n forward U)
    (R : LiteralMoviePorts M movie face upper m forward V) (hDis : Disjoint U V)
    {base : HalfOpenLatticeBox 3} {minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hA : StationaryUnaryBatchGeometry base A.orientedParkingClip minimum rawBound clearance pad minimumPort separation far)
    (hR : StationaryUnaryBatchGeometry base R.orientedParkingClip minimum rawBound clearance pad minimumPort separation far)
    (hCross : ∀ p q, (A.orientedParkingClip p).footprint.SeparatedBy
      (R.orientedParkingClip q).footprint (separation : ℤ)) :
    StationaryUnaryBatchGeometry base (A.append R hDis).orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := by
  exact ⟨A.append_oriented_geometry R hDis
      (fun X => StationaryUnaryRod base X minimum rawBound clearance) hA.rod hR.rod,
    A.append_oriented_geometry R hDis
      (fun X => X.footprint.NormalContactWidth base X.normal (pad + (M : ℕ))) hA.contact hR.contact,
    A.append_oriented_geometry R hDis
      (fun X => ∀ j ≠ X.normal, (minimumPort : ℤ) ≤ X.footprint.upper j - X.footprint.lower j) hA.width hR.width,
    A.append_oriented_pairwise R hDis separation hA.pair hR.pair hCross,
    A.append_oriented_geometry R hDis
      (fun X => (far : ℤ) ≤ X.footprint.lower X.normal - base.lower X.normal ∨
        (far : ℤ) ≤ base.upper X.normal - X.footprint.upper X.normal) hA.farEnd hR.farEnd⟩

end LiteralMoviePorts
end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray

variable {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {W : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B W reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes)

theorem unaryGeometry {minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hMinM : minimum ≤ (M : ℕ)) (hMin : minimum ≤ width) (hBound : width + (M : ℕ) ≤ rawBound)
    (hClear : clearance ≤ reserve) (hGuard : (clearance : ℤ) ≤ guard) (hReserve : 0 < reserve)
    (hPad : pad + (M : ℕ) ≤ reserve) (hPort : minimumPort ≤ width) (hPair : (separation : ℤ) ≤ guard)
    (hFar : far ≤ stationGuard) :
    StationaryUnaryBatchGeometry B R.sources.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := by
  exact ⟨R.sources.orientedParkingClip_ordinaryRod B minimum width rawBound clearance reserve guard
      hMinM hMin hBound hClear hGuard hReserve R.sourceWidth R.sourceWall,
    R.sources.orientedParkingClip_contact_width B reserve pad guard hPad R.sourceWall,
    fun p j hj => (Int.ofNat_le.mpr hPort).trans (R.sources.orientedParkingClip_short_lower width R.sourceWidth p j hj),
    fun _ _ h => (R.sourcePair h).lower_gap hPair,
    fun p => (R.orientedSource_farMargin p).imp ((Int.ofNat_le.mpr hFar).trans ·) ((Int.ofNat_le.mpr hFar).trans ·)⟩

theorem clears_stock {κ : Type} (stock : κ → HalfOpenLatticeBox 3) (key : κ → σ)
    (hNest : ∀ q, (stock q).IsNestedIn (boxes (key q))) (gap : ℕ) (hGap : gap ≤ stationGuard) :
    ∀ p q, (R.sources.orientedParkingClip p).footprint.SeparatedBy (stock q) (gap : ℤ) := by
  intro p q
  exact (((R.sourceStation p (key q)).symm.mono_endpoints
    (fun j => ⟨(hNest q j).1, (hNest q j).2.2⟩)).symm).lower_gap (Int.ofNat_le.mpr hGap)

theorem append_unaryGeometry {common runBound : ℕ} {runRegion : Finset (Site 4)} {κ : Type}
    (run : LiteralMoviePorts M movie (if reverse then W.lower else W.upper) common runBound (!reverse) runRegion)
    (hWidth : width + (M : ℕ) ≤ common)
    (owner : Fin run.count → κ) (runReserve : κ → HalfOpenLatticeBox 3)
    (hNest : ∀ q, (run.orientedParkingClip q).footprint.IsNestedIn (runReserve (owner q)))
    (hRunClear : ∀ p q, (R.sources.footprint p).SeparatedBy (runReserve q) (stationGuard : ℤ))
    {minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hPairGap : separation ≤ stationGuard)
    (hA : StationaryUnaryBatchGeometry B R.sources.orientedParkingClip minimum rawBound clearance pad minimumPort separation far)
    (hR : StationaryUnaryBatchGeometry B run.orientedParkingClip minimum rawBound clearance pad minimumPort separation far) :
    let exterior := R.sources.weakenBounds hWidth (show sourceBound ≤ sourceBound from le_rfl)
    ∃ hDis : Disjoint R.ports runRegion,
      StationaryUnaryBatchGeometry B (exterior.append run hDis).orientedParkingClip
        minimum rawBound clearance pad minimumPort separation far ∧
      (∀ p q, (R.sources.orientedParkingClip p).footprint.SeparatedBy
        (run.orientedParkingClip q).footprint (stationGuard : ℤ)) := by
  intro exterior
  have hClips : exterior.orientedParkingClip = R.sources.orientedParkingClip :=
    funext (R.sources.weakenBounds_orientedClip hWidth le_rfl)
  have hCross (p : Fin R.sources.count) (q : Fin run.count) :
      (R.sources.orientedParkingClip p).footprint.SeparatedBy (run.orientedParkingClip q).footprint (stationGuard : ℤ) :=
    ((hRunClear p (owner q)).symm.mono_endpoints
      (fun j => ⟨(hNest q j).1, (hNest q j).2.2⟩)).symm
  have hMixed (p : Fin exterior.count) (q : Fin run.count) :
      (exterior.orientedParkingClip p).footprint.SeparatedBy (run.orientedParkingClip q).footprint (stationGuard : ℤ) := by
    rw [hClips]
    exact hCross p q
  have hDis := exterior.disjoint_regions_of_orientedFootprints run
    (fun p q => (hMixed p q).disjoint_finsetCells (Int.natCast_nonneg _))
  have hExterior : StationaryUnaryBatchGeometry B exterior.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := hClips.symm ▸ hA
  exact ⟨hDis, exterior.append_unaryBatchGeometry run hDis hExterior hR
    (fun p q => (hMixed p q).lower_gap (Int.ofNat_le.mpr hPairGap)), hCross⟩

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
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

def protectedRunBatchAssignedOwner (W : ScheduledMovieRealization S)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    ↥(W.eventAssignedRuns b) := by
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  refine ⟨key.1.val, Finset.mem_filter.mpr ⟨mem_physicalRunInventory _, ?_⟩⟩
  exact (S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p |>.2.2

theorem protectedRunBatch_exact_reserve
    (W : ScheduledMovieRealization S) (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let r := S.protectedRunBatchAssignedOwner direction Q ha upper hWidth hDis b W p
    (T.box p).IsNestedIn (W.runFootprint r.val).reserve ∧
      (T.orientedParkingClip p).footprint.IsNestedIn (W.eventRunBase r.val) := by
  intro T r
  have h := S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p
  change (T.box p).IsNestedIn (W.physicalBox r.val.val) ∧
    (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox r.val.val) movie) at h
  rw [W.physicalBox_eq_run r.val] at h
  exact h

include ha upper hWidth hDis in
theorem protectedRunBatch_region_subset_wrappedPhysical
    (W : ScheduledMovieRealization S) (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve) :
    S.protectedRunSourceRegion direction Q b ⊆ W.wrappedPhysical := by
  let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
  rw [← T.cover, W.wrappedPhysical_eq_native_union_run]
  intro u hu
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
  let r := S.protectedRunBatchAssignedOwner direction Q ha upper hWidth hDis b W p
  have hNested := (S.protectedRunBatch_exact_reserve direction Q ha upper hWidth hDis b W hReserve p).1
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨r.val, mem_physicalRunInventory r.val, hNested.finsetCells_subset hp⟩)

theorem protectedRunBatch_unaryBatchGeometry
    {g0 B0 G minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hGeom : ∀ q ∈ I, DirectionalHoleAdmissible A (B q) movie M g0 B0 G (kind q))
    (hUpper : upper ≤ rawBound) (hClear : clearance ≤ g0) (hBuffer : clearance ≤ buffer)
    (hBufferPos : 0 < buffer) (hMinimum : minimum ≤ a) (hPort : minimumPort ≤ a)
    (hPad : pad + (M : ℕ) ≤ a)
    (hNormal : ∀ r p, (a : ℤ) ≤ ((Q r).packet.port p).upper (physicalRunAxis r).val -
      ((Q r).packet.port p).lower (physicalRunAxis r).val)
    (hMargin : ∀ r p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
      (clearance : ℤ) ≤ ((Q r).packet.port p).lower j - A.lower j ∧
      (clearance : ℤ) ≤ A.upper j - ((Q r).packet.port p).upper j)
    (hFar : far ≤ buffer)
    (hPair : let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
      Pairwise fun p q => (T.orientedParkingClip p).footprint.SeparatedBy
        (T.orientedParkingClip q).footprint (separation : ℤ)) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    StationaryUnaryBatchGeometry (projectedLatticeBox A movie) T.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := by
  intro T
  have h := S.protectedRunBatch_unary_geometry direction Q ha upper hWidth hDis b
    hGeom hUpper hClear hBuffer hBufferPos hMinimum hPort hPad hNormal hMargin
  refine ⟨fun p => (h p).1, fun p _ => (h p).2.1, fun p => (h p).2.2, hPair, ?_⟩
  intro p C
  let k := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let X := S.protectedRunPortClip direction Q ha upper hWidth k
  have hClip : X = T.asPeriodicMovieClip p := S.protectedRunBatchGlobalKey_clip direction Q ha upper hWidth hDis b p
  have hEnds := S.protectedRunPortClip_far_normal_endpoint direction Q ha upper hWidth k
  change (buffer : ℤ) ≤ X.normalStart - A.lower X.axis ∨
    (buffer : ℤ) ≤ A.upper X.axis - (X.normalStart + (X.normalLength : ℤ)) at hEnds
  rw [X.normalLength_cast] at hEnds
  simp only [PeriodicMovieClip.normalStart, PeriodicMovieClip.axis, add_sub_cancel] at hEnds
  rw [hClip] at hEnds
  exact hEnds.imp ((Int.ofNat_le.mpr hFar).trans ·) ((Int.ofNat_le.mpr hFar).trans ·)

theorem protectedRunBatch_append_actualOrdinaryBirth
    {σ υ : Type} {V : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset υ} {exitBoxes : υ → HalfOpenLatticeBox 3}
    (W : ScheduledMovieRealization S) (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (birth : LiteralCohortTags.ActualOrdinaryBirth P M movie (projectedLatticeBox A movie) V reverse compartments event
      mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard guard
      W.wrappedPhysical stationary boxes exitKeys exitBoxes)
    (hFace : (if direction b then (S.band b).upper else (S.band b).lower) =
      if reverse then V.lower else V.upper) (hDirection : direction b = !reverse)
    (hUpper : width + (M : ℕ) ≤ upper)
    (hClear : ∀ p (r : ↥(W.eventAssignedRuns b)), (birth.sources.footprint p).SeparatedBy
      (W.eventRunBase r.val) (stationGuard : ℤ))
    {minimum rawBound clearance pad minimumPort separation far : ℕ}
    (hPairGap : separation ≤ stationGuard)
    (hBirth : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) birth.sources.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far)
    (hRun : let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
      StationaryUnaryBatchGeometry (projectedLatticeBox A movie) T.orientedParkingClip
        minimum rawBound clearance pad minimumPort separation far) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let run := T.castFaceDirection hFace hDirection
    let exterior := birth.sources.weakenBounds hUpper (show sourceBound ≤ sourceBound from le_rfl)
    ∃ hDisjoint : Disjoint birth.ports (S.protectedRunSourceRegion direction Q b),
      StationaryUnaryBatchGeometry (projectedLatticeBox A movie) (exterior.append run hDisjoint).orientedParkingClip
        minimum rawBound clearance pad minimumPort separation far ∧
      (∀ p q, (birth.sources.orientedParkingClip p).footprint.SeparatedBy
        (T.orientedParkingClip q).footprint (stationGuard : ℤ)) := by
  intro T run exterior
  have hClip : run.orientedParkingClip = T.orientedParkingClip := funext (T.castFaceDirection_orientedClip hFace hDirection)
  let owner := S.protectedRunBatchAssignedOwner direction Q ha upper hWidth hDis b W
  have hNest (p : Fin run.count) : (run.orientedParkingClip p).footprint.IsNestedIn (W.eventRunBase (owner p).val) := by
    rw [hClip]
    exact (S.protectedRunBatch_exact_reserve direction Q ha upper hWidth hDis b W hReserve p).2
  have hR : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) run.orientedParkingClip
      minimum rawBound clearance pad minimumPort separation far := hClip.symm ▸ hRun
  obtain ⟨hApart, hShape, hCross⟩ := birth.append_unaryGeometry run hUpper owner
    (fun r => W.eventRunBase r.val) hNest hClear hPairGap hBirth hR
  exact ⟨hApart, hShape, by simpa only [hClip] using hCross⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie
