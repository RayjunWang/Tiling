import Theorems.RectangleTilingsUniformNonspanningRunPackets
import Theorems.RectangleTilingsOrientedRunDisjointness
import Theorems.RectangleTilingsScheduledRunOwnerUniqueness
import Theorems.RectangleTilingsRunCollectorOrientation

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_nonspanning_packets_on_schedule_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum buffer a K sideBound : ℕ,
      0 < minimum ∧ floor ≤ minimum ∧ 0 < buffer ∧ floor ≤ buffer ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard : ℕ, ∃ baseMinimum : ℕ,
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
      (bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
      (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
      (basePadding margin bound clearance : ℕ),
    baseMinimum ≤ basePadding → padding ≤ S.padding → basePadding + (M : ℕ) + margin ≤ clearance →
    maxWidth + bottom + top ≤ clearance →
    1 + 2 * (bound + 2 * basePadding + (M : ℕ)) ≤ clearance →
    (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
    (∀ j, 2 * (minimum : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    ∃ packet : ∀ r : PhysicalRunIndex I kind,
      NonspanningOrientedRunPacket P A (B r.val) movie (physicalRunAxis r).val M bottom top
        (bound + 2 * basePadding + (M : ℕ)) a (2 * K) (S.band (S.assign r))
        (runTowardCollector (S.band (S.assign r)) S.time.lo) buffer gapFloor guard sideBound padding,
      Pairwise (fun r s => Disjoint (packet r).reserve.finsetCells (packet s).reserve.finsetCells) ∧
      ∀ r q, q ∈ I → r.val ≠ q → Disjoint (packet r).reserve.finsetCells (B q).finsetCells := by
  classical
  obtain ⟨D, hD, make⟩ := hP.exists_uniform_nonspanningRunPackets_four movie
  refine ⟨D, hD, fun M hM hD floor => ?_⟩
  obtain ⟨minimum, buffer, a, K, sideBound, hMin, hMinFloor, hBuf, hBufFloor, hAFloor, ha, make⟩ :=
    make M hM hD floor
  refine ⟨minimum, buffer, a, K, sideBound, hMin, hMinFloor, hBuf, hBufFloor, hAFloor, ha, fun gapFloor => ?_⟩
  obtain ⟨padding, make⟩ := make gapFloor
  refine ⟨padding, fun guard => ?_⟩
  obtain ⟨baseMinimum, make⟩ := make guard
  refine ⟨baseMinimum, ?_⟩
  intro ι inst A I B kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    basePadding margin bound clearance hBase hEarly hClear hShort hSpace hWide hLong hGeom hSep
  let forward (r : PhysicalRunIndex I kind) := runTowardCollector (S.band (S.assign r)) S.time.lo
  let expansion := bound + 2 * basePadding + (M : ℕ)
  have hPositive (r : PhysicalRunIndex I kind) : (B r.val).lower movie < (B r.val).upper movie := by
    have h := (hGeom r.val r.property.1).minimum_width movie
    have hm : (0 : ℤ) < minimum := Int.natCast_pos.mpr hMin
    omega
  have hLength : 0 < length := by
    have h := S.time.chronology.cell_positive S.time.collector.isLt
    rw [S.time.collector_lower, S.time.collector_upper] at h
    omega
  have hBounds (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band c).lower ∧
      (S.band c).upper ≤ A.upper movie - (top : ℤ) ∧ (S.band c).width + bottom + top ≤ clearance := by
    have hc' : c ∈ S.clusters := by rw [← S.order_cover]; exact List.mem_toFinset.mpr hc
    have h := S.band_bounds c hc'
    exact ⟨h.1, h.2.2.1, (Nat.add_le_add_right (Nat.add_le_add_right h.2.2.2 _) _).trans hShort⟩
  have hBuild (r : PhysicalRunIndex I kind) : Nonempty
      (NonspanningOrientedRunPacket P A (B r.val) movie (physicalRunAxis r).val M bottom top
        expansion a (2 * K) (S.band (S.assign r)) (forward r) buffer gapFloor guard sideBound padding) := by
    have hContact := S.run_events_at_assignment hPositive r
    have hRGeom := hGeom r.val r.property.1
    rw [physicalRunAxis_kind r] at hRGeom
    have hLower : if (B r.val).lower movie = A.lower movie then
        (S.band (S.assign r)).lower = A.lower movie + (bottom : ℤ)
        else (S.band (S.assign r)).lower + (padding : ℤ) ≤ (B r.val).lower movie := by
      have h := hContact.2.1
      split_ifs at h ⊢ with he
      · exact h
      · have hp := Int.ofNat_le.mpr hEarly; omega
    have hUpper : if (B r.val).upper movie = A.upper movie then
        (S.band (S.assign r)).upper = A.upper movie - (top : ℤ)
        else (B r.val).upper movie + (padding : ℤ) ≤ (S.band (S.assign r)).upper := by
      have h := hContact.2.2
      split_ifs at h ⊢ with he
      · exact h
      · have hp := Int.ofNat_le.mpr hEarly; omega
    have hOwner : S.assign r ∈ S.clusters := by rw [← S.order_cover]; exact List.mem_toFinset.mpr (S.assigned r)
    exact make (physicalRunAxis r) basePadding margin bound clearance hBase hClear A (B r.val)
      hRGeom hWide (hLong _) bottom top (S.band (S.assign r)) (hBounds _ (S.assigned r)).1
      (hBounds _ (S.assigned r)).2.1 hLower hUpper (forward r)
      (S.time.run_orientation_allowed hLength r.val (S.assign r) hOwner S.padding hContact.2.1 hContact.2.2)
  let packet (r : PhysicalRunIndex I kind) := Classical.choice (hBuild r)
  let runs := physicalRunInventory I kind
  have hAll (r : PhysicalRunIndex I kind) : r ∈ runs := mem_physicalRunInventory r
  have hDis := scheduledRunReserve_pairwise runs S.ordered S.assign S.band (fun r => (physicalRunAxis r).val)
    A (fun r => B r.val) (fun r => (packet r).reserve) movie bottom top expansion clearance
    (fun r => (packet r).geometry) (fun r _ => S.assigned r) S.order_separated hBounds
    (by dsimp only [expansion] at hSpace ⊢; omega)
    (fun r _ => hPositive r)
    (fun r _ s _ hne => hSep r.property.1 s.property.1 (fun h => hne (Subtype.ext h)))
  refine ⟨packet, (fun _ _ hne => hDis (hAll _) (hAll _) hne), ?_⟩
  intro r q hq hrq
  exact (packet r).geometry.avoids_otherHole (hPositive r) (hBounds _ (S.assigned r)).2.2 (by
    change 1 + 2 * expansion ≤ clearance at hSpace
    omega) (hSep r.property.1 hq hrq)

def ScheduledMovieRealization.ofNonspanningFamily
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (expansion a K buffer gapFloor guard sideBound groupBound : ℕ)
    (forward : PhysicalRunIndex I kind → Bool)
    (packet : ∀ r : PhysicalRunIndex I kind,
      NonspanningOrientedRunPacket P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K
        (S.band (S.assign r)) (forward r) buffer gapFloor guard sideBound groupBound)
    (hDis : Pairwise fun p q => Disjoint (packet p).reserve.finsetCells (packet q).reserve.finsetCells)
    (hAvoid : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (packet p).reserve.finsetCells (B q).finsetCells) :
    ScheduledMovieRealization S where
  expansion := expansion
  minSide := a
  portBound := K
  packet r := (packet r).toScheduledRunPortPacket
  run_disjoint := hDis
  run_avoids_physical := hAvoid

end ContinuousRectangleTilings
