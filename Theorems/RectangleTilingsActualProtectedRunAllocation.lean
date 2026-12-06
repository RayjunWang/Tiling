import Theorems.RectangleTilingsUniformProtectedRunSources
import Theorems.RectangleTilingsOrientedRunDisjointness
import Theorems.RectangleTilingsScheduledRunOwnerUniqueness
import Theorems.RectangleTilingsRunCollectorOrientation

/-! Build the real scheduled reserves and source windows together on
the original physical inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_protectedRunSources_on_schedule_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K extra : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard : ℕ, ∃ baseMinimum : ℕ,
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
      (bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
      (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
      (basePadding margin bound clearance buffer : ℕ),
      0 < buffer → baseMinimum ≤ basePadding → padding ≤ S.padding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      maxWidth + bottom + top ≤ clearance →
      1 + 2 * (bound + 2 * basePadding + (M : ℕ)) ≤ clearance →
      (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
      (∀ j, 2 * (buffer : ℤ) + 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
      ∃ packet : ∀ r : PhysicalRunIndex I kind,
        ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top
          (bound + 2 * basePadding + (M : ℕ)) a K buffer (S.band (S.assign r))
          (runTowardCollector (S.band (S.assign r)) S.time.lo),
        (∀ r p j, j ≠ (physicalRunAxis r).val →
          ((packet r).packet.port p).upper j - ((packet r).packet.port p).lower j ≤ (extra : ℤ)) ∧
        (∀ r, Pairwise fun p q => ((packet r).packet.port p).SeparatedBy
          ((packet r).packet.port q) (gapFloor : ℤ)) ∧
        (∀ r, ∃ T : RunPortSupportGroups (packet r).packet.port movie (physicalRunAxis r).val guard,
          T.HasBoundedFootprints padding) ∧
        Pairwise (fun r s => Disjoint (packet r).packet.reserve.finsetCells (packet s).packet.reserve.finsetCells) ∧
        ∀ r q, q ∈ I → r.val ≠ q → Disjoint (packet r).packet.reserve.finsetCells (B q).finsetCells := by
  classical
  obtain ⟨D, hD, make⟩ := hP.exists_uniform_protectedRunSources_four movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, extra, hMin, hMinFloor, hAFloor, ha, make⟩ := make M hM hDM floor
  refine ⟨minimum, a, K, extra, hMin, hMinFloor, hAFloor, ha, fun gapFloor => ?_⟩
  obtain ⟨padding, make⟩ := make gapFloor
  refine ⟨padding, fun guard => ?_⟩
  obtain ⟨baseMinimum, make⟩ := make guard
  refine ⟨baseMinimum, ?_⟩
  intro ι inst A I B kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    basePadding margin bound clearance buffer hBuffer hBase hEarly hClear hShort hSpace hWide hLong hGeom hSep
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
  have hBuild (r : PhysicalRunIndex I kind) :
      ∃ R : ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
          (S.band (S.assign r)) (forward r),
        (∀ p j, j ≠ (physicalRunAxis r).val →
          (R.packet.port p).upper j - (R.packet.port p).lower j ≤ (extra : ℤ)) ∧
        (Pairwise fun p q => (R.packet.port p).SeparatedBy (R.packet.port q) (gapFloor : ℤ)) ∧
        ∃ T : RunPortSupportGroups R.packet.port movie (physicalRunAxis r).val guard,
          T.HasBoundedFootprints padding := by
    have hContact := S.run_events_at_assignment hPositive r
    have hRGeom := hGeom r.val r.property.1
    rw [physicalRunAxis_kind r] at hRGeom
    have hLower : if (B r.val).lower movie = A.lower movie then
        (S.band (S.assign r)).lower = A.lower movie + (bottom : ℤ)
        else (S.band (S.assign r)).lower + (padding : ℤ) ≤ (B r.val).lower movie := by
      have h := hContact.2.1
      split_ifs at h ⊢ with he
      · exact h
      · have hp : (padding : ℤ) ≤ S.padding := Int.ofNat_le.mpr hEarly
        omega
    have hUpper : if (B r.val).upper movie = A.upper movie then
        (S.band (S.assign r)).upper = A.upper movie - (top : ℤ)
        else (B r.val).upper movie + (padding : ℤ) ≤ (S.band (S.assign r)).upper := by
      have h := hContact.2.2
      split_ifs at h ⊢ with he
      · exact h
      · have hp : (padding : ℤ) ≤ S.padding := Int.ofNat_le.mpr hEarly
        omega
    have hOwner : S.assign r ∈ S.clusters := by rw [← S.order_cover]; exact List.mem_toFinset.mpr (S.assigned r)
    exact make (physicalRunAxis r) A (B r.val) bottom top basePadding margin bound clearance buffer
      (S.band (S.assign r)) hBuffer hBase hClear hRGeom (fun j _ => hWide j) (hLong (physicalRunAxis r).val)
      (hBounds _ (S.assigned r)).1
      (hBounds _ (S.assigned r)).2.1 hLower hUpper (forward r)
      (S.time.run_orientation_allowed hLength r.val (S.assign r) hOwner S.padding hContact.2.1 hContact.2.2)
  let packet (r : PhysicalRunIndex I kind) := (hBuild r).choose
  let runs := physicalRunInventory I kind
  have hAll (r : PhysicalRunIndex I kind) : r ∈ runs := mem_physicalRunInventory r
  have hDis := scheduledRunReserve_pairwise runs S.ordered S.assign S.band (fun r => (physicalRunAxis r).val)
    A (fun r => B r.val) (fun r => (packet r).packet.reserve) movie bottom top expansion clearance
    (fun r => (packet r).packet.geometry)
    (fun r _ => S.assigned r) S.order_separated hBounds (by dsimp only [expansion] at hSpace ⊢; omega)
    (fun r _ => hPositive r)
    (fun r _ s _ hne => hSep r.property.1 s.property.1 (fun h => hne (Subtype.ext h)))
  refine ⟨packet, fun r => (hBuild r).choose_spec.1,
    fun r => (hBuild r).choose_spec.2.1, fun r => (hBuild r).choose_spec.2.2,
    (fun _ _ hne => hDis (hAll _) (hAll _) hne), ?_⟩
  intro r q hq hrq
  exact (packet r).packet.geometry.avoids_otherHole (hPositive r) (hBounds _ (S.assigned r)).2.2 (by
    change 1 + 2 * expansion ≤ clearance at hSpace
    omega) (hSep r.property.1 hq hrq)

end ContinuousRectangleTilings
