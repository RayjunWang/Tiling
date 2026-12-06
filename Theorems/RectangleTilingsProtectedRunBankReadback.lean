import Theorems.RectangleTilingsActualMovieBank
import Theorems.RectangleTilingsProtectedRunBatchParkingKeys
import Theorems.RectangleTilingsProtectedRunGroupSafety
import Theorems.RectangleTilingsScheduledUnaryParking
import Theorems.RectangleTilingsScheduledRunOwnerUniqueness
import Theorems.RectangleTilingsRunCollectorOrientation

/-! The actual protected run outlets keep the registered full wrapper
of their own source, even after orientation and local batch reindexing. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)

theorem orientedParkingClip_footprint (p : Fin T.count) :
    (T.orientedParkingClip p).footprint = projectedLatticeBox (T.box p) movie := rfl

theorem footprint_separated_from_same_face {p q : Fin T.count} {guard : ℤ}
    (hGuard : 0 ≤ guard) (h : (T.box p).SeparatedBy (T.box q) guard) :
    (T.orientedParkingClip p).footprint.SeparatedBy (T.orientedParkingClip q).footprint guard := by
  have hp := (T.transverse p movie (T.normal_ne p).symm).1
  have hq := (T.transverse q movie (T.normal_ne q).symm).1
  have hAxis : ¬ ((T.box p).upper movie + guard ≤ (T.box q).lower movie ∨
    (T.box q).upper movie + guard ≤ (T.box p).lower movie) := by
    have hP := T.on_face p
    have hQ := T.on_face q
    cases forward
    · simp only [Bool.false_eq_true, if_false] at hP hQ
      omega
    · simp only [if_true] at hP hQ
      omega
  obtain ⟨axis, hSep⟩ := h
  have hNe : axis ≠ movie := by
    rintro rfl
    exact hAxis hSep
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hNe
  exact ⟨j, hSep⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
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

theorem protectedRunBatch_nested_owner
    (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
    (T.box p).IsNestedIn (W.physicalBox key.1.val.val) ∧
      (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox key.1.val.val) movie) := by
  intro T key
  let r := key.1.val
  have hBox := S.protectedRunBatchGlobalKey_box direction Q ha upper hWidth hDis b p
  have hPort : (S.protectedRunPortClip direction Q ha upper hWidth key).box = (Q r).packet.port key.2 :=
    ((Q r).literalPorts_withBound ha (physicalRunAxis r).property upper (hWidth r)).asPeriodicMovieClip_box key.2
  have hOwner : W.physicalBox r.val = (Q r).packet.reserve :=
    (W.physicalBox_eq_run r).trans (hReserve r)
  have hPositive (j : Fin 4) : (T.box p).lower j < (T.box p).upper j := by
    by_cases h : j = T.normal p
    · subst j
      exact T.normal_pos p
    · exact sub_pos.mp (T.transverse p j h).1
  have hCells : (T.box p).finsetCells ⊆ (W.physicalBox r.val).finsetCells := by
    rw [← hBox, hPort, hOwner]
    exact (Q r).packet.port_in_reserve key.2
  have hNested : (T.box p).IsNestedIn (W.physicalBox r.val) := by
    intro j
    have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive hCells j
    exact ⟨h.1, (hPositive j).le, h.2⟩
  exact ⟨hNested, fun j => hNested (movie.succAbove j)⟩

theorem protectedRunBatch_avoids_bank
    (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    {mesh : ℕ+} {phase : Site 3} {keys : Finset κ}
    {room : HalfOpenLatticeBox 3} {size space margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) size space margin)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count)
    (q : κ) (hq : q ∈ keys) (n : Fin 3) :
    Disjoint (L.box (q, n)).finsetCells
      ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).orientedParkingClip p).footprint.finsetCells := by
  let key := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let owner := key.1.val.val
  have hOwner : Sum.inl owner ∈ ScheduledMovieRealization.bankObstacleKeys I :=
    Finset.inl_mem_disjSum.mpr key.1.val.property.1
  have hNest := (S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p).2
  exact ((L.clears_obstacles (q, n) hq (.inl owner) hOwner).disjoint_finsetCells
    (Int.natCast_nonneg space)).mono_right hNest.finsetCells_subset

theorem protectedRunBatch_pairwise_oriented_clear
    {clearance separation : ℕ} (hShort : maxWidth + bottom + top ≤ clearance)
    (hClear : separation + expansion + expansion ≤ clearance)
    (hPositive : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hApart : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hSameRun : ∀ r : PhysicalRunIndex I kind,
      Pairwise fun p q => ((Q r).packet.port p).SeparatedBy ((Q r).packet.port q) (separation : ℤ)) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    Pairwise fun p q => (T.orientedParkingClip p).footprint.SeparatedBy
      (T.orientedParkingClip q).footprint (separation : ℤ) := by
  intro T
  let group := S.orientedSourceGroup b
  let ξ := Σ r : ↥group, Fin (Q r.val).packet.count
  obtain ⟨e, hRead⟩ := S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b
  let footprint (p : ξ) := projectedLatticeBox ((Q p.1.val).packet.port p.2) movie
  let outer (r : ↥group) := projectedLatticeBox (Q r.val).packet.reserve movie
  have nested (p : ξ) : (footprint p).IsNestedIn (outer p.1) := by
    have hPos (j : Fin 4) : ((Q p.1.val).packet.port p.2).lower j < ((Q p.1.val).packet.port p.2).upper j := by
      by_cases h : j = (physicalRunAxis p.1.val).val
      · subst j
        exact ((Q p.1.val).normal_periodic p.2).1
      · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le ((Q p.1.val).packet.port_minimum p.2 j h))
    intro j
    have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos
      ((Q p.1.val).packet.port_in_reserve p.2) (movie.succAbove j)
    exact ⟨h.1, (hPos (movie.succAbove j)).le, h.2⟩
  have hBoth : Pairwise fun p q : ξ => (footprint p).SeparatedBy (footprint q) (separation : ℤ) := by
    rintro ⟨r, p⟩ ⟨s, q⟩ hne
    by_cases he : r = s
    · subst s
      have hpq : p ≠ q := fun h => hne (by cases h; rfl)
      let V := (Q r.val).literalPorts_withBound ha (physicalRunAxis r.val).property upper (hWidth r.val)
      exact V.footprint_separated_from_same_face (Int.natCast_nonneg separation) (hSameRun r.val hpq)
    · have hOwner : S.assign r.val = S.assign s.val :=
        (Finset.mem_filter.mp r.property).2.trans (Finset.mem_filter.mp s.property).2.symm
      have hPair := S.protectedRun_reserves_projected_separated_sameBand direction Q hShort hClear
        hPositive hApart (fun h => he (Subtype.ext h)) hOwner
      have h₁ := hPair.mono_endpoints (A := footprint ⟨r, p⟩)
        (fun j => ⟨(nested ⟨r, p⟩ j).1, (nested ⟨r, p⟩ j).2.2⟩)
      exact (h₁.symm.mono_endpoints (A := footprint ⟨s, q⟩)
        (fun j => ⟨(nested ⟨s, q⟩ j).1, (nested ⟨s, q⟩ j).2.2⟩)).symm
  intro p q hne
  have hSep := hBoth (fun h => hne (e.injective h))
  change (projectedLatticeBox ((Q (e p).1.val).packet.port (e p).2) movie).SeparatedBy
    (projectedLatticeBox ((Q (e q).1.val).packet.port (e q).2) movie) (separation : ℤ) at hSep
  rw [← (hRead p).1, ← (hRead q).1] at hSep
  exact hSep

theorem assignedRunBand_width_ge_padding
    (hLength : 0 < length) {g0 B0 G : ℕ} (hBottom : bottom < g0) (hTop : top < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (r : PhysicalRunIndex I kind) : S.padding ≤ (S.band (S.assign r)).width := by
  have hPos (s : PhysicalRunIndex I kind) : (B s.val).lower movie < (B s.val).upper movie := by
    have h := (hGeom s.val s.property.1).minimum_width movie
    have h0 : (0 : ℤ) < g0 := Int.natCast_pos.mpr ((Nat.zero_le bottom).trans_lt hBottom)
    omega
  obtain ⟨_, hL, hU⟩ := S.run_events_at_assignment hPos r
  have hOwner : S.assign r ∈ S.clusters := by
    rw [← S.order_cover]
    exact List.mem_toFinset.mpr (S.assigned r)
  have hAllowed := S.time.run_orientation_allowed hLength r.val (S.assign r) hOwner S.padding hL hU
  have hSize := (hGeom r.val r.property.1).minimum_width movie
  have hb : (bottom : ℤ) < g0 := Int.ofNat_lt.mpr hBottom
  have ht : (top : ℤ) < g0 := Int.ofNat_lt.mpr hTop
  apply Int.ofNat_le.mp
  rw [EventInterval.width_cast]
  by_cases hDir : runTowardCollector (S.band (S.assign r)) S.time.lo = true
  · simp only [if_pos hDir] at hAllowed
    rw [if_neg hAllowed] at hU
    by_cases h : (B r.val).lower movie = A.lower movie
    · rw [if_pos h] at hL
      omega
    · rw [if_neg h] at hL
      have hPad := Int.natCast_nonneg S.padding
      omega
  · simp only [if_neg hDir] at hAllowed
    rw [if_neg hAllowed] at hL
    by_cases h : (B r.val).upper movie = A.upper movie
    · rw [if_pos h] at hU
      omega
    · rw [if_neg h] at hU
      have hPad := Int.natCast_nonneg S.padding
      omega

/-- Even when the wrapper spans an outer cap, the positive run port can
be entirely in the periodic band. The independently fixed outlet width
only needs to fit inside the early run padding. -/
theorem protectedRunBatch_starts_in_oriented_band
    (hLength : 0 < length) {g0 B0 G : ℕ} (hBottom : bottom < g0) (hTop : top < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hPadding : upper ≤ S.padding)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    ((S.band b).movieOriented (direction b)).lower ≤ (T.orientedParkingClip p).start := by
  intro T
  obtain ⟨e, hRead⟩ := S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b
  have hAssigned := (hRead p).2.2
  have hBand := S.assignedRunBand_width_ge_padding hLength hBottom hTop hGeom (e p).1.val
  rw [hAssigned] at hBand
  let V := (S.band b).movieOriented (direction b)
  have hBound : (T.orientedParkingClip p).width ≤ V.width := by
    change T.movieWidth p ≤ V.width
    rw [(S.band b).movieOriented_width (direction b)]
    exact (T.movieWidth_pos_le p).2.trans (hPadding.trans hBand)
  have hFace : (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) = V.upper := by
    rw [T.orientedParkingClip_end p]
    by_cases h : direction b = true
    · simp only [V, EventInterval.movieOriented, if_pos h]
    · simp only [V, EventInterval.movieOriented, if_neg h]
  have hCast := Int.ofNat_le.mpr hBound
  have hWidthCast := V.width_cast
  change V.lower ≤ _
  omega

end ContinuousRectangleTilings.ScheduledDirectionalMovie
