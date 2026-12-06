import Theorems.RectangleTilingsProtectedRunBatchReadback
import Theorems.RectangleTilingsRunPortGroupHulls
import Theorems.RectangleTilingsNativeForeignClearance

/-! Distinct original runs in one scheduled band have late separation
between their real reserves. Group hulls stay inside those reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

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

theorem protectedRun_reserves_projected_separated_sameBand
    {clearance margin : ℕ} (hShort : maxWidth + bottom + top ≤ clearance)
    (hClear : margin + expansion + expansion ≤ clearance)
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hApart : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    {r s : PhysicalRunIndex I kind} (hne : r ≠ s) (hSame : S.assign r = S.assign s) :
    (projectedLatticeBox (Q r).packet.reserve movie).SeparatedBy
      (projectedLatticeBox (Q s).packet.reserve movie) (margin : ℤ) := by
  have hOwn : S.assign r ∈ S.clusters := by
    rw [← S.order_cover]
    exact List.mem_toFinset.mpr (S.assigned r)
  have hb := (S.band_bounds _ hOwn).2.2.2
  have hWidth : (S.band (S.assign r)).width + bottom + top ≤ clearance := by omega
  have hT : ScheduledRunReserve A (B s.val) (Q s).packet.reserve movie
      (physicalRunAxis s).val bottom top expansion (S.band (S.assign r)) := by
    have h := (Q s).packet.geometry
    exact (congrArg (fun c => ScheduledRunReserve A (B s.val) (Q s).packet.reserve movie
      (physicalRunAxis s).val bottom top expansion (S.band c)) hSame.symm) ▸ h
  exact (Q r).packet.geometry.projected_separated_sameBand hT
    (hPos _ r.property.1) (hPos _ s.property.1) hWidth hClear
    (hApart r.property.1 s.property.1 (fun h => hne (Subtype.ext h)))

theorem protectedRun_groupHull_nested
    (ha : 0 < a) (r : PhysicalRunIndex I kind) {guard : ℕ}
    (G : RunPortSupportGroups (Q r).packet.port movie (physicalRunAxis r).val guard)
    (side : Bool) (hSide : (G.fragments side).Nonempty) :
    (G.hull side hSide).IsNestedIn (Q r).packet.reserve := by
  apply G.hull_nested side hSide
  intro p hp j
  have hPositive (k : Fin 4) : ((Q r).packet.port p).lower k < ((Q r).packet.port p).upper k := by
    by_cases he : k = (physicalRunAxis r).val
    · subst k
      exact ((Q r).normal_periodic p).1
    · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le ((Q r).packet.port_minimum p k he))
  obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive
    ((Q r).packet.port_in_reserve p) j
  exact ⟨hl, (hPositive j).le, hu⟩

theorem protectedRun_groupHulls_projected_separated
    (ha : 0 < a) {clearance margin guard : ℕ} (hShort : maxWidth + bottom + top ≤ clearance)
    (hClear : margin + expansion + expansion ≤ clearance)
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hApart : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    {r s : PhysicalRunIndex I kind} (hne : r ≠ s) (hSame : S.assign r = S.assign s)
    (R : RunPortSupportGroups (Q r).packet.port movie (physicalRunAxis r).val guard)
    (T : RunPortSupportGroups (Q s).packet.port movie (physicalRunAxis s).val guard)
    (sideR sideT : Bool) (hR : (R.fragments sideR).Nonempty) (hT : (T.fragments sideT).Nonempty) :
    (projectedLatticeBox (R.hull sideR hR) movie).SeparatedBy
      (projectedLatticeBox (T.hull sideT hT) movie) (margin : ℤ) := by
  have h := S.protectedRun_reserves_projected_separated_sameBand direction Q hShort hClear hPos hApart hne hSame
  have hn₁ := S.protectedRun_groupHull_nested direction Q ha r R sideR hR
  have hn₂ := S.protectedRun_groupHull_nested direction Q ha s T sideT hT
  have hl := h.mono_endpoints (A := projectedLatticeBox (R.hull sideR hR) movie)
    (fun j => ⟨(hn₁ (movie.succAbove j)).1, (hn₁ (movie.succAbove j)).2.2⟩)
  have hr := hl.symm.mono_endpoints (A := projectedLatticeBox (T.hull sideT hT) movie)
    (fun j => ⟨(hn₂ (movie.succAbove j)).1, (hn₂ (movie.succAbove j)).2.2⟩)
  exact hr.symm

theorem protectedRun_reserve_projected_separated_from_active
    {clearance margin : ℕ} (hShort : maxWidth + bottom + top ≤ clearance)
    (hClear : margin + expansion ≤ clearance)
    {r : PhysicalRunIndex I kind} (hPos : (B r.val).lower movie < (B r.val).upper movie)
    (other : HalfOpenLatticeBox 4)
    (hSep : (B r.val).SeparatedBy other (clearance : ℤ))
    (z : ℤ)
    (hZ : runBandLower A movie bottom (S.band (S.assign r)) ≤ z ∧
      z < runBandUpper A movie top (S.band (S.assign r)) ∧ other.lower movie ≤ z ∧ z < other.upper movie) :
    (projectedLatticeBox (Q r).packet.reserve movie).SeparatedBy (projectedLatticeBox other movie) (margin : ℤ) := by
  let R := (Q r).packet.geometry
  let band := S.band (S.assign r)
  let lo := runBandLower A movie bottom band
  let hi := runBandUpper A movie top band
  have hOwn : S.assign r ∈ S.clusters := by
    rw [← S.order_cover]
    exact List.mem_toFinset.mpr (S.assigned r)
  have hb := (S.band_bounds _ hOwn).2.2.2
  have hWidth : band.width + bottom + top ≤ clearance := by dsimp only [band]; omega
  have hWindow : hi - lo ≤ (clearance : ℤ) :=
    (runBand_width A movie bottom top band).trans (Int.ofNat_le.mpr hWidth)
  have hRun : lo ≤ (B r.val).lower movie ∧ (B r.val).lower movie < hi ∧
      (B r.val).lower movie ≤ (B r.val).lower movie ∧ (B r.val).lower movie < (B r.val).upper movie :=
    ⟨R.in_band.1.trans (R.contains_hole movie).1,
      hPos.trans_le ((R.contains_hole movie).2.2.trans R.in_band.2), le_rfl, hPos⟩
  obtain ⟨j, hJ | hJ⟩ := hSep.projected_of_shortMovieBand movie lo hi _ z hWindow hRun hZ
  · refine ⟨j, Or.inl ?_⟩
    have hExpand := (R.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)).2
    have he : (margin : ℤ) + (expansion : ℤ) ≤ clearance := by exact_mod_cast hClear
    change ((Q r).packet.reserve).upper (movie.succAbove j) + (margin : ℤ) ≤ other.lower (movie.succAbove j)
    change (B r.val).upper (movie.succAbove j) + (clearance : ℤ) ≤ other.lower (movie.succAbove j) at hJ
    omega
  · refine ⟨j, Or.inr ?_⟩
    have hExpand := (R.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)).1
    have he : (margin : ℤ) + (expansion : ℤ) ≤ clearance := by exact_mod_cast hClear
    change other.upper (movie.succAbove j) + (margin : ℤ) ≤ ((Q r).packet.reserve).lower (movie.succAbove j)
    change other.upper (movie.succAbove j) + (clearance : ℤ) ≤ (B r.val).lower (movie.succAbove j) at hJ
    omega

end ContinuousRectangleTilings.ScheduledDirectionalMovie

