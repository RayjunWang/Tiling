import Theorems.RectangleTilingsPrescribedCapChartRoom
import Theorems.RectangleTilingsRealizedUpperCapMachine
import Theorems.RectangleTilingsSharedEndpointHeldGeometry

/-! Compile the actual upper cap in the already reserved shared endpoint room. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

def upperCapEndpointTag (M : ℕ+) (events top : ℕ) : MovieEndpointTag M events :=
  (none, true, ⟨top % (M : ℕ), Nat.mod_lt _ M.pos⟩)

/-- The selected cap does not allocate a second machine. It uses the
already fixed cap compartment and emits the original physical channels
with exact positional readback of every final array carrier. -/
theorem TwoAxisCondition.exists_realizedUpperCap_inSharedEndpoint_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor pad : ℕ) (hPad : 0 < pad) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ aperture minScale capHeight : ℕ, ∃ radius : ℤ,
    0 < aperture ∧ floor ≤ aperture ∧ 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount arrayGap : ℕ, ∃ roomFloor coarse arrayBound portBound : ℕ,
    0 < coarse ∧
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
      {capWidth : ℕ} {space : ℤ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
      (events side width depth margin outerMargin reserveGap : ℕ)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap),
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    2 * I.card ≤ capCount → 0 < side → roomFloor ≤ side → capHeight ≤ top →
    4 * coarse ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ p ∈ Y.owners, G.machine.SeparatedBy (Y.chart.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) := by
  obtain ⟨aperture, minScale, capHeight, radius, hAperture, hFloor, hMin, hRadius, build⟩ :=
    hP.exists_jointChartCapOpenPorts_four M hM movie floor pad hPad guard hGuard
  refine ⟨aperture, minScale, capHeight, radius, hAperture, hFloor, hMin, hRadius, ?_⟩
  intro scale hs hPhase capCount arrayGap
  let chartCount := ((2 * (capCount + 1) + 2) * (2 * (capCount + 1) + 2)) ^ 3 + 27 * capCount + 1
  obtain ⟨roomFloor, fat, clearance, arrayBound, portBound, hFat, hGap, build⟩ :=
    build scale hs hPhase capCount chartCount arrayGap
  let coarse := 27 * fat + 1
  refine ⟨roomFloor, coarse, arrayBound, portBound, by dsimp [coarse]; omega, ?_⟩
  intro ι κ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth space X
    regularGuard lookWidth lookReach Y events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRF hTop hOuter hBase hSpan hClear
  let room := G.room tag
  let physical := Y.owners.biUnion fun p => (Y.footprint p).finsetCells
  let start := A.upper movie - (top : ℤ)
  have hN : Y.owners.card ≤ capCount := Y.card_le.trans hCount
  have hRoom : room.IsNestedIn base := by
    intro j
    exact ⟨(G.nested j).1.trans (G.roomNested tag j).1, (G.roomNested tag j).2.1,
      (G.roomNested tag j).2.2.trans (G.nested j).2.2⟩
  have hRPos (j : Fin 3) : room.lower j < room.upper j :=
    lt_of_sub_pos ((G.roomWidth tag j).symm ▸ Int.natCast_pos.mpr hSide)
  have hRoomLower (j : Fin 3) : 4 * (coarse : ℤ) ≤ room.lower j - base.lower j := by
    have h := G.nested_room_margin (R := room) (t := tag) (fun _ => ⟨le_rfl, (hRPos _).le, le_rfl⟩) j
    change base.lower j + (outerMargin : ℤ) ≤ room.lower j ∧ _ at h
    have ho : 4 * (coarse : ℤ) ≤ outerMargin := by exact_mod_cast hOuter
    omega
  have hRoomUpper (j : Fin 3) : 4 * (coarse : ℤ) ≤ base.upper j - room.upper j := by
    have h := G.nested_room_margin (R := room) (t := tag) (fun _ => ⟨le_rfl, (hRPos _).le, le_rfl⟩) j
    change _ ∧ room.upper j + (outerMargin : ℤ) ≤ base.upper j at h
    have ho : 4 * (coarse : ℤ) ≤ outerMargin := by exact_mod_cast hOuter
    omega
  have hRoomClear (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) :
      room.SeparatedBy (Y.chart.outer p) (6 * (coarse : ℤ) + 1) := by
    obtain ⟨j, h | h⟩ := hClear p hp
    · exact ⟨j, Or.inl (by have h' := (G.roomNested tag j).2.2; change room.upper j ≤ _ at h'; omega)⟩
    · exact ⟨j, Or.inr (by have h' := (G.roomNested tag j).1; change _ ≤ room.lower j at h'; omega)⟩
  have hOuterWidths (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) (j : Fin 3) :
      (coarse : ℤ) ≤ (Y.chart.outer p).upper j - (Y.chart.outer p).lower j :=
    (Int.ofNat_le.mpr (le_max_right pad coarse)).trans (Y.chart.fat p hp j)
  obtain ⟨chart, hChart, mark, hMarked⟩ := exists_capCoreChart_containing_prescribed_room Y.owners base room
    Y.chart.outer fat coarse hFat (by dsimp [coarse]; omega) hBase hRoom hRPos hRoomLower hRoomUpper
    Y.chart.nested hOuterWidths Y.chart.nonspanning Y.chart.wall_lower Y.chart.wall_upper Y.chart.separated hRoomClear
  have hChartCount : chart.count ≤ chartCount := hChart.trans (by dsimp [chartCount]; gcongr)
  have hED : (Y.owners : Set ((ι ⊕ ι) ⊕ ι)).PairwiseDisjoint
      (fun p => (Y.chart.outer p).finsetCells) :=
    fun _ hp _ hq hne => (Y.chart.separated hp hq hne).disjoint_finsetCells (by positivity)
  have hRoomWidth (j : Fin 3) : (roomFloor : ℤ) ≤ room.upper j - room.lower j :=
    (Int.ofNat_le.mpr hRF).trans_eq (G.roomWidth tag j).symm
  have hMargins (q : ↥Y.owners) (p : Fin (Y.chart.collars q).count) :
      let j := (Y.chart.collars q).normal p
      (pad : ℤ) ≤ ((Y.chart.collars q).box p).upper j - ((Y.chart.collars q).box p).lower j ∧
      base.lower j + (pad : ℤ) ≤ ((Y.chart.collars q).box p).lower j ∧
      ((Y.chart.collars q).box p).upper j + (pad : ℤ) ≤ base.upper j :=
    ⟨Y.chart.port_width q p, Y.chart.port_wall q p⟩
  obtain ⟨k, hk, atoms, U, ports, hType, hInset, hApart, hArrayCore, hPortWidth, hPortPair,
    hPhysical, hAvoid, hNormal, hDisjoint, hSubset, hTile, hTransverse, hFar⟩ :=
    build Y.owners base Y.chart.outer Y.footprint hN Y.chart.inner Y.chart.nested hED
      (fun p hp j => (Int.ofNat_le.mpr (le_max_left pad coarse)).trans (Y.chart.fat p hp j))
      hSpan Y.neutral chart mark room hChartCount hMarked hRoomWidth start top space hTop Y.chart.collars hMargins Y.chart.outside
  have hArrayApart : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun p => (arrayFootprint movie (atoms p) scale).finsetCells) :=
    fun _ _ _ _ hne => (hApart hne).disjoint_finsetCells (Int.natCast_nonneg clearance)
  have hPhysicalIn : physical ⊆ base.finsetCells := Finset.biUnion_subset.mpr fun p hp =>
    (Y.chart.inner p hp).finsetCells_subset.trans (Y.chart.nested p hp).finsetCells_subset
  have hArrayRead : arrayInputPrefix Finset.univ movie scale start atoms =
      extrudedRegion movie start top (Finset.univ.biUnion fun p => (arrayFootprint movie (atoms p) scale).finsetCells) := by
    rw [arrayInputPrefix, extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    rw [hType p]
  obtain ⟨D, out, _, hFrom, hDCount, ⟨portKey, hPortKey⟩, hStage⟩ :=
    exists_protectedFinalArrayCapStage Finset.univ atoms base.finsetCells physical start top (aperture + (M : ℕ))
      portBound U ports (hMin.trans_le hs) hPhysicalIn (fun p _ => hType p) hArrayApart
      (fun p hp => ((Finset.subset_biUnion_of_mem _ hp).trans hArrayCore).trans Finset.sdiff_subset)
      (by rwa [hArrayRead]) (by rwa [hArrayRead]) (by rwa [hArrayRead])
  have hHeights (p : ArrayCarrier P) (hp : p ∈ D.carriers) : D.height p = top := by
    obtain ⟨r, _, hr⟩ := hFrom p hp
    exact (congrArg Atom.height hr).trans (hType r)
  have hGapZ : (arrayGap : ℤ) ≤ clearance := Int.ofNat_le.mpr hGap
  have hDGap (p : ArrayCarrier P) (hp : p ∈ D.carriers) (j : Fin 3) :
      room.lower j + (arrayGap : ℤ) ≤ (arrayFootprint movie (D.atom p) scale).lower j ∧
      (arrayFootprint movie (D.atom p) scale).upper j + (arrayGap : ℤ) ≤ room.upper j := by
    obtain ⟨r, _, hr⟩ := hFrom p hp
    rw [hr]
    have h := hInset r j
    change room.lower j + (clearance : ℤ) ≤ (arrayFootprint movie (atoms r) scale).lower j ∧
      (arrayFootprint movie (atoms r) scale).upper j + (clearance : ℤ) ≤ room.upper j at h
    exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  have hDNest (p : ArrayCarrier P) (hp : p ∈ D.carriers) :
      (arrayFootprint movie (D.atom p) scale).IsNestedIn room := by
    intro j
    have h := hDGap p hp j
    have hm := Int.natCast_nonneg arrayGap
    have he : (arrayFootprint movie (D.atom p) scale).lower j ≤ (arrayFootprint movie (D.atom p) scale).upper j := by
      rw [← sub_nonneg, arrayFootprint_width]
      positivity
    exact ⟨by omega, he, by omega⟩
  have hDP : (D.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (D.atom p) scale).SeparatedBy (arrayFootprint movie (D.atom q) scale) (arrayGap : ℤ) := by
    intro p hp q hq hne
    obtain ⟨r, _, hr⟩ := hFrom p hp
    obtain ⟨s, _, ht⟩ := hFrom q hq
    have he : r ≠ s := by
      intro h
      subst s
      have eq := hr.trans ht.symm
      exact hne (by cases p; cases q; cases eq; rfl)
    rw [hr, ht]
    exact (hApart he).lower_gap hGapZ
  have hSlots : D.OutputRoomSlots M G.machine width arrayGap := by
    have hFits (j : Fin 3) (C : HalfOpenLatticeBox 3)
        (h : C = arrayGridStrip G.machine 0 width (movieEndpointRow tag).val ∨
          C = arrayGridStrip G.machine 1 width (movieEndpointColumn tag).val) :
        C.lower j ≤ room.lower j ∧ room.lower j ≤ room.upper j ∧ room.upper j ≤ C.upper j := by
      obtain ⟨hl, hu⟩ := G.strips tag j C h
      change _ ≤ room.lower j at hl
      change room.upper j + _ ≤ _ at hu
      have hm := Int.natCast_nonneg margin
      exact ⟨by omega, (hRPos j).le, by omega⟩
    have hR : room.IsNestedIn (arrayGridStrip G.machine 0 width (top % (M : ℕ) + 1)) := by
      intro j
      apply hFits j
      exact Or.inl rfl
    have hL : room.IsNestedIn (arrayGridStrip G.machine 1 width 0) := by
      intro j
      apply hFits j
      exact Or.inr rfl
    exact D.outputRoomSlots_of_room M G.machine room width arrayGap (top % (M : ℕ))
      (fun p hp => congrArg (fun u => u % (M : ℕ)) (hHeights p hp)) hR hL hDGap
  have hAvoid' (p : Fin out.count) (q : ↥Y.owners) (hq : (Y.chart.collars q).count = 0) :
      (out.footprint p).SeparatedBy (Y.chart.outer q.val) 0 := by
    rw [(hPortKey p).1]
    exact hAvoid (portKey p) q hq
  refine ⟨
    { machine := G.machine
      cell := G.room ∘ e
      array := D
      channels := _
      ports := out
      machine_size := ?_
      machine_avoid := G.originalAvoid
      cell_nested := fun p => G.roomNested (e p)
      cell_size := fun p => G.roomWidth (e p)
      cell_strips := fun p j C h => G.strips (e p) j C h
      cell_pair := fun p q h => G.roomPair (e.injective.ne h)
      array_count := hDCount.le.trans (by simpa only [Finset.card_univ, Fintype.card_fin] using hk)
      array_heights := hHeights
      array_slots := hSlots
      port_width := ?_
      port_pair := ?_
      active_clear := ?_
      no_outlet_clear := hAvoid'
      neighbor_clear := Y.ports_clear_guard out hStage hAvoid'
      normal_wall := ?_
      stage := Y.stage_readback D (ArrayBoundary.empty P movie scale) _ hStage
      transverse_guard := ?_
      normal_far := ?_ }, rfl, hDNest, hDP⟩
  · intro j
    fin_cases j
    · change G.machine.upper 0 - G.machine.lower 0 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ)
      rw [G.lateralSize 0 (by decide), add_sub_cancel_left, Nat.cast_mul]
    · change G.machine.upper 1 - G.machine.lower 1 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ)
      rw [G.lateralSize 1 (by decide), add_sub_cancel_left, Nat.cast_mul]
    · exact G.depthSize
  · intro p j hj
    rw [(hPortKey p).2.2 j]
    exact hPortWidth (portKey p) j (hj.trans_eq (hPortKey p).2.1)
  · intro p q hn
    rw [(hPortKey p).1, (hPortKey q).1]
    exact hPortPair (portKey.injective.ne hn)
  · intro p q hq
    rw [(hPortKey p).1, ← X.owner_exact q hq]
    exact hPhysical (portKey p) (.inl q) (Finset.inl_mem_disjSum.mpr hq)
  · intro p j hj
    rw [(hPortKey p).1]
    exact hNormal (portKey p) j (hj.trans (hPortKey p).2.1)
  · intro p j hj
    rw [(hPortKey p).1]
    exact hTransverse (portKey p) j (fun h => hj (h.trans (hPortKey p).2.1.symm))
  · intro p j hj
    rw [(hPortKey p).1]
    exact hFar (portKey p) j (hj.trans (hPortKey p).2.1)

end ContinuousRectangleTilings
