import Theorems.RectangleTilingsOutsideBridgeArrayCharge
import Theorems.RectangleTilingsExactMovieChannelCharges
import Theorems.RectangleTilingsCausalOutsideSourceBalance
import Theorems.RectangleTilingsRealizedRunSourceBatches

/-! At the machine seams the parked streams and their original owned run
ports are both neutral for the array comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical BigOperators

private theorem Finset.biUnion_inter_cells {ι Ω : Type} [DecidableEq Ω]
    (I : Finset ι) (U : ι → Finset Ω) (slab : Finset Ω) :
    I.biUnion U ∩ slab = I.biUnion (fun p => U p ∩ slab) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  exact ⟨fun ⟨⟨p, hp, hu⟩, hs⟩ => ⟨p, hp, hu, hs⟩, fun ⟨p, hp, hu, hs⟩ => ⟨⟨p, hp, hu⟩, hs⟩⟩

theorem PeriodicMovieClip.mapped_charge_clipped_literal_family {κ : Type} {P : Finset (Box 4)}
    {M : ℕ+} {movie : Fin 4} (J : Finset κ) (clip : κ → PeriodicMovieClip M movie)
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hInside : ∀ p ∈ J, (clip p).footprint.finsetCells ⊆ base)
    (hPair : (J : Set κ).PairwiseDisjoint fun p => (clip p).movieCells) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      ((J.biUnion fun p => (clip p).movieCells) ∩ extrudedRegion movie start height base)) = 0 := by
  rw [Finset.biUnion_inter_cells, finiteRegionCharge_biUnion_disjoint _ _ _
    (fun p hp q hq hne => (hPair hp hq hne).mono Finset.inter_subset_left Finset.inter_subset_left), map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  simpa only [PeriodicMovieClip.movieCells, extrudedRegion_box] using (clip p).mapped_clipped_charge_zero base
    (hInside p hp) start height (P := P)

private theorem PeriodicMovieClip.footprint_subset_of_cells_subset {M : ℕ+} {movie : Fin 4}
    (X : PeriodicMovieClip M movie) (A : HalfOpenLatticeBox 4) (hWidth : 0 < X.width)
    (hSubset : X.movieCells ⊆ A.finsetCells) : X.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells := by
  intro v hv
  let u : Site 4 := movie.insertNth X.start v
  have hCell : u ∈ X.movieCells := (mem_extrudedRegion _ _ _ _ u).mpr (by
    simp only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr hWidth), hv⟩)
  apply ((projectedLatticeBox A movie).mem_finsetCells_iff v).mpr
  intro j
  simpa only [u, Fin.insertNth_apply_succAbove] using (A.mem_finsetCells_iff u).mp (hSubset hCell) (movie.succAbove j)

/-- The indexed run clips are literally the chosen oriented packet ports.
Their disjoint union is the ownership reserve of the realized movie. -/
theorem ScheduledDirectionalMovie.exists_literal_run_clips
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {oldExpansion oldA oldK : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
    (direction : Finset (PhysicalMovieEvent ι) → Bool)
    (Q : ∀ r : PhysicalRunIndex I kind,
      OrientedScheduledRunPacket P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K
        (S.band (S.assign r)) (direction (S.assign r)))
    (ha : 0 < a)
    (hNormal : ∀ r : PhysicalRunIndex I kind,
      (B r.val).lower (physicalRunAxis r).val < (B r.val).upper (physicalRunAxis r).val)
    (hAllowed : ∀ r : PhysicalRunIndex I kind,
      if direction (S.assign r) then (B r.val).upper movie ≠ A.upper movie else (B r.val).lower movie ≠ A.lower movie)
    (hDis : Pairwise fun p q => Disjoint (Q p).reserve.finsetCells (Q q).reserve.finsetCells)
    (hAvoid : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (Q p).reserve.finsetCells (B q).finsetCells) :
    let W := ScheduledMovieRealization.ofOrientedFamily (S := S) expansion a K (fun r => direction (S.assign r)) Q hDis hAvoid
    let keys := Σ r : ↥(physicalRunInventory I kind), Fin (Q r.val).count
    ∃ clip : keys → PeriodicMovieClip M movie,
      (Finset.univ.biUnion fun p => (clip p).movieCells) = W.runChannels ∧
      (∀ p, (clip p).footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) ∧
      Pairwise fun p q => Disjoint (clip p).movieCells (clip q).movieCells := by
  intro W keys
  let ports (r : PhysicalRunIndex I kind) := (Q r).sourcePorts ha (hNormal r) (physicalRunAxis r).property (hAllowed r)
  let clip (p : keys) := (ports p.1.val).asPeriodicMovieClip p.2
  have hCells (p : keys) : (clip p).movieCells = ((Q p.1.val).port p.2).finsetCells :=
    (ports p.1.val).asPeriodicMovieClip_cells p.2
  have hReserve (p : keys) : (clip p).movieCells ⊆ (Q p.1.val).reserve.finsetCells := by
    intro u hu
    exact (Q p.1.val).footprint (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hCells p ▸ hu⟩))
  refine ⟨clip, ?_, ?_, ?_⟩
  · ext u
    change u ∈ (Finset.univ.biUnion fun p => (clip p).movieCells) ↔
      u ∈ (physicalRunInventory I kind).biUnion fun r => (Q r).ports
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, OrientedScheduledRunPacket.ports, hCells]
    exact ⟨fun ⟨⟨⟨r, hr⟩, p⟩, hp⟩ => ⟨r, hr, p, hp⟩, fun ⟨r, hr, p, hp⟩ => ⟨⟨⟨r, hr⟩, p⟩, hp⟩⟩
  · intro p
    exact (clip p).footprint_subset_of_cells_subset A ((ports p.1.val).movieWidth_pos_le p.2).1
      ((hReserve p).trans (Q p.1.val).geometry.in_ambient.finsetCells_subset)
  · rintro ⟨r, j⟩ ⟨s, k⟩ hne
    by_cases hrs : r = s
    · subst s
      rw [hCells, hCells]
      exact (Q r.val).port_disjoint (fun h => hne (by cases h; rfl))
    · exact (hDis (fun h => hrs (Subtype.ext h))).mono (hReserve ⟨r, j⟩) (hReserve ⟨s, k⟩)

theorem StraightMovieBridge.mapped_charge_clipped_bridge_family {κ : Type} {P : Finset (Box 4)}
    {M : ℕ+} {movie : Fin 4} (J : Finset κ) (X : κ → StraightMovieBridge M movie)
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hInside : ∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ base)
    (hPair : (J : Set κ).PairwiseDisjoint fun p => (X p).cells) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      ((J.biUnion fun p => (X p).cells) ∩ extrudedRegion movie start height base)) = 0 := by
  have hRead : ((J.biUnion fun p => (X p).cells) ∩ extrudedRegion movie start height base) =
      (J.biUnion fun p => (X p).cells).filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter, mem_extrudedRegion]
    constructor
    · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩
    · rintro ⟨h, hl, hu⟩
      obtain ⟨p, hp, hu'⟩ := Finset.mem_biUnion.mp h
      exact ⟨h, hl, hu, hInside p hp (((X p).movieCells_mem u).mp hu').2.2⟩
  rw [hRead]
  exact StraightMovieBridge.mappedCharge_biUnion_time_clip_zero J X start (start + (height : ℤ)) hPair

namespace ScheduledMovieRealization

theorem mapped_ownedOutside_additions_zero
    {ι κ τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) (J : Finset κ) (X : κ → StraightMovieBridge M movie)
    (E : Finset τ) (original : τ → PeriodicMovieClip M movie)
    (hOwner : (J.biUnion fun p => (X p).cells) ∩ W.wrappedPhysical = W.runChannels)
    (hRun : (E.biUnion fun p => (original p).movieCells) = W.runChannels)
    (hInside : ∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hOriginal : ∀ p ∈ E, (original p).footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hPair : (J : Set κ).PairwiseDisjoint fun p => (X p).cells)
    (hOriginalPair : (E : Set τ).PairwiseDisjoint fun p => (original p).movieCells)
    (start : ℤ) (height : ℕ) :
    let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P
      (((J.biUnion fun p => (X p).cells) ∩ slab) \ W.wrappedPhysical)) = 0 := by
  intro slab
  let Z := (J.biUnion fun p => (X p).cells) ∩ slab
  have hTotal := StraightMovieBridge.mapped_charge_clipped_bridge_family (P := P) J X
    (projectedLatticeBox A movie).finsetCells start height hInside hPair
  have hPart : Z ∩ W.wrappedPhysical = (E.biUnion fun p => (original p).movieCells) ∩ slab := by
    rw [hRun, ← hOwner]
    ext u
    simp only [Z, Finset.mem_inter]
    tauto
  have hClipped := PeriodicMovieClip.mapped_charge_clipped_literal_family (P := P) E original
    (projectedLatticeBox A movie).finsetCells start height hOriginal hOriginalPair
  change regionChargeToArrayLaurent P M movie (finiteRegionCharge P (Z \ W.wrappedPhysical)) = 0
  rw [show Z \ W.wrappedPhysical = Z \ (Z ∩ W.wrappedPhysical) by ext u; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto,
    finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_left, map_sub, hPart]
  exact sub_eq_zero.mpr (hTotal.trans hClipped.symm)

end ScheduledMovieRealization
end ContinuousRectangleTilings
