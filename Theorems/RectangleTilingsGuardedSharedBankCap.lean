import Theorems.RectangleTilingsGuardedSharedRealizedUpperCap
import Theorems.RectangleTilingsGuardedChartCapOpenPorts
import Theorems.RectangleTilingsReflectActualCollaredCap
import Theorems.RectangleTilingsRealizedUpperCapMachine
import Theorems.RectangleTilingsSharedEndpointHeldGeometry

/-! Preserve the actual upper-cap stage while keeping the fixed bank outside every raw source. -/

set_option autoImplicit false
set_option maxHeartbeats 22500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

/-- The selected cap retains the common room and all actual array keys.
The extra bank compartments contribute positive zero-outlet collars and no physical hole. -/
theorem TwoAxisCondition.exists_guarded_realizedUpperCap_avoidingProtectedRooms_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ aperture : ℕ, 0 < aperture ∧ floor ≤ aperture ∧
    ∀ pad : ℕ, 0 < pad → ∀ guard : ℤ, 0 ≤ guard →
    ∃ minScale capHeight : ℕ, ∃ radius : ℤ, 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount : ℕ, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
    ∀ arrayGap : ℕ, ∀ space : ℤ, 0 ≤ space → ∃ roomFloor : ℕ,
    ∀ {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
      {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
      (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
      (C : MixedCapCollars P M movie (projectedLatticeBox A movie)
        (Y.owners.disjSum bank) (Sum.elim Y.footprint blank)
        (A.upper movie - (top : ℤ)) top pad coarse radius space)
      (events side width depth margin outerMargin reserveGap : ℕ)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap),
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    2 * I.card + bank.card ≤ capCount → 0 < side → roomFloor ≤ side → capHeight ≤ top →
    ((Y.owners.disjSum bank).biUnion (fun p => ((Sum.elim Y.footprint blank) p).finsetCells) =
      Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) →
    (∀ p, C.outer (.inl p) = Y.chart.outer p) →
    (∀ (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = 0) →
    (∀ (q : ↥bank), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) →
    4 * coarse ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ p ∈ Y.owners.disjSum bank, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧
      0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers →
        (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p q, q ∈ bank → (Z.ports.footprint p).SeparatedBy (C.outer (.inr q)) 0) := by
  obtain ⟨aperture, hAperture, hFloor, build⟩ :=
    hP.exists_guardedChartCapOpenPorts_onFixedRoom_four M hM movie floor
  refine ⟨aperture, hAperture, hFloor, ?_⟩
  intro pad hPad guard hGuard
  obtain ⟨minScale, capHeight, radius, hMin, hRadius, build⟩ := build pad hPad guard hGuard
  refine ⟨minScale, capHeight, radius, hMin, hRadius, ?_⟩
  intro scale hs hPhase capCount
  let chartCount := ((2 * (capCount + 1) + 2) * (2 * (capCount + 1) + 2)) ^ 3 + 27 * capCount + 1
  obtain ⟨fat, arrayBound, portBound, hFat, build⟩ :=
    build scale hs hPhase capCount chartCount
  let coarse := 27 * fat + 1
  refine ⟨coarse, arrayBound, portBound, by dsimp [coarse]; omega, ?_⟩
  intro arrayGap space hSpace
  obtain ⟨roomFloor, build⟩ := build arrayGap space hSpace
  refine ⟨roomFloor, ?_⟩
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth X
    regularGuard lookWidth lookReach Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRF hTop hPhysRead hOldOuter hOldNo hBankNo hOuter hBase hSpan hClear
  let room := G.room tag
  let keys := Y.owners.disjSum bank
  let F := Sum.elim Y.footprint blank
  let physical := keys.biUnion fun p => (F p).finsetCells
  let start := A.upper movie - (top : ℤ)
  have hRead : physical = Y.owners.biUnion (fun p => (Y.footprint p).finsetCells) := hPhysRead
  have hN : keys.card ≤ capCount := by
    rw [show keys = Y.owners.disjSum bank from rfl, Finset.card_disjSum]
    exact (Nat.add_le_add_right Y.card_le _).trans hCount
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
  have hOuterWidths (p : ((ι ⊕ ι) ⊕ ι) ⊕ ζ) (hp : p ∈ keys) (j : Fin 3) :
      (coarse : ℤ) ≤ (C.outer p).upper j - (C.outer p).lower j :=
    (Int.ofNat_le.mpr (le_max_right pad coarse)).trans (C.fat p hp j)
  obtain ⟨chart, hChart, mark, hMarked⟩ := exists_capCoreChart_containing_prescribed_room keys base room
    C.outer fat coarse hFat (by dsimp [coarse]; omega) hBase hRoom hRPos hRoomLower hRoomUpper
    C.nested hOuterWidths C.nonspanning C.wall_lower C.wall_upper C.separated hClear
  have hChartCount : chart.count ≤ chartCount := hChart.trans (by dsimp [chartCount]; gcongr)
  have hED : (keys : Set (((ι ⊕ ι) ⊕ ι) ⊕ ζ)).PairwiseDisjoint
      (fun p => (C.outer p).finsetCells) :=
    fun _ hp _ hq hne => (C.separated hp hq hne).disjoint_finsetCells (by positivity)
  have hRoomWidth (j : Fin 3) : (roomFloor : ℤ) ≤ room.upper j - room.lower j :=
    (Int.ofNat_le.mpr hRF).trans_eq (G.roomWidth tag j).symm
  have hMargins (q : ↥keys) (p : Fin (C.collars q).count) :
      let j := (C.collars q).normal p
      (pad : ℤ) ≤ ((C.collars q).box p).upper j - ((C.collars q).box p).lower j ∧
      base.lower j + (pad : ℤ) ≤ ((C.collars q).box p).lower j ∧
      ((C.collars q).box p).upper j + (pad : ℤ) ≤ base.upper j :=
    ⟨C.port_width q p, C.port_wall q p⟩
  have hNeutral : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ physical) = 0 := by
    rw [hRead]
    exact Y.neutral
  obtain ⟨D, U, ports, hPortsPos, hDCount, hHeights, hDNest, hDGap, hDP, hPortWidth, hPortPair, hPhysical, hArray,
    hAvoid, hTransverse, hNormal, hArrayBase, hArrayApart, hSubset, hTile⟩ :=
    build keys base C.outer F hN C.inner C.nested hED
      (fun p hp j => (Int.ofNat_le.mpr (le_max_left pad coarse)).trans (C.fat p hp j))
      hSpan hNeutral chart mark room hChartCount hMarked hRoomWidth start top hTop
      C.collars hMargins C.outside
  have hPhysicalIn : physical ⊆ base.finsetCells := Finset.biUnion_subset.mpr fun p hp =>
    (C.inner p hp).finsetCells_subset.trans (C.nested p hp).finsetCells_subset
  obtain ⟨out, portKey, hPortKey, hStage⟩ := D.reflect_preparedCollaredCap base.finsetCells physical
    start top (aperture + (M : ℕ)) portBound U ports hHeights hArrayBase hPhysicalIn hArrayApart hSubset hTile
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
    rw [← hOldOuter q.val]
    exact hAvoid (portKey p) ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩ (hOldNo q hq)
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
      array_count := hDCount
      array_heights := hHeights
      array_slots := hSlots
      port_width := ?_
      port_pair := ?_
      active_clear := ?_
      no_outlet_clear := hAvoid'
      neighbor_clear := Y.ports_clear_guard out hStage hAvoid'
      normal_wall := ?_
      stage := Y.stage_readback D (ArrayBoundary.empty P movie scale) _
        (by rw [← hRead]; exact hStage)
      transverse_guard := ?_
      normal_far := ?_ }, rfl, Nat.zero_lt_of_lt (portKey.symm ⟨0, hPortsPos⟩).isLt, hDNest, hDP, ?_, ?_⟩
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
    exact hPhysical (portKey p) (.inl (.inl q)) (Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hq))
  · intro p j hj
    rw [(hPortKey p).1]
    exact ⟨(hNormal (portKey p) j (hj.trans (hPortKey p).2.1)).2.1,
      (hNormal (portKey p) j (hj.trans (hPortKey p).2.1)).2.2.1⟩
  · intro p j hj
    rw [(hPortKey p).1]
    exact hTransverse (portKey p) j (fun h => hj (h.trans (hPortKey p).2.1.symm))
  · intro p j hj
    rw [(hPortKey p).1]
    have h := hNormal (portKey p) j (hj.trans (hPortKey p).2.1)
    exact ⟨h.1, h.2.2.2⟩
  · intro p q hq
    rw [(hPortKey p).1]
    exact hArray (portKey p) q hq
  · intro p q hq
    rw [(hPortKey p).1]
    let key : ↥keys := ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩
    exact hAvoid (portKey p) key (hBankNo ⟨q, hq⟩)

/-- Compatibility for compartments already separated from the whole machine. -/
theorem TwoAxisCondition.exists_guarded_realizedUpperCap_withProtectedBank_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ aperture : ℕ, 0 < aperture ∧ floor ≤ aperture ∧
    ∀ pad : ℕ, 0 < pad → ∀ guard : ℤ, 0 ≤ guard →
    ∃ minScale capHeight : ℕ, ∃ radius : ℤ, 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount : ℕ, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
    ∀ arrayGap : ℕ, ∀ space : ℤ, 0 ≤ space → ∃ roomFloor : ℕ,
    ∀ {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
      {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
      (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
      (C : MixedCapCollars P M movie (projectedLatticeBox A movie)
        (Y.owners.disjSum bank) (Sum.elim Y.footprint blank)
        (A.upper movie - (top : ℤ)) top pad coarse radius space)
      (events side width depth margin outerMargin reserveGap : ℕ)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap),
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    2 * I.card + bank.card ≤ capCount → 0 < side → roomFloor ≤ side → capHeight ≤ top →
    ((Y.owners.disjSum bank).biUnion (fun p => ((Sum.elim Y.footprint blank) p).finsetCells) =
      Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) →
    (∀ p, C.outer (.inl p) = Y.chart.outer p) →
    (∀ (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = 0) →
    (∀ (q : ↥bank), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) →
    4 * coarse ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ p ∈ Y.owners.disjSum bank, G.machine.SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧
      0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers →
        (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p q, q ∈ bank → (Z.ports.footprint p).SeparatedBy (C.outer (.inr q)) 0) := by
  obtain ⟨aperture, hap, hfloor, build⟩ :=
    hP.exists_guarded_realizedUpperCap_avoidingProtectedRooms_four M hM movie floor
  refine ⟨aperture, hap, hfloor, ?_⟩
  intro pad hpad guard hguard
  obtain ⟨minScale, capHeight, radius, hmin, hradius, build⟩ := build pad hpad guard hguard
  refine ⟨minScale, capHeight, radius, hmin, hradius, ?_⟩
  intro scale hs hphase capCount
  obtain ⟨coarse, arrayBound, portBound, hcoarse, build⟩ := build scale hs hphase capCount
  refine ⟨coarse, arrayBound, portBound, hcoarse, ?_⟩
  intro arrayGap space hspace
  obtain ⟨roomFloor, realize⟩ := build arrayGap space hspace
  refine ⟨roomFloor, ?_⟩
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth X
    regularGuard lookWidth lookReach Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hSpan hClear
  exact realize W T X Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hSpan
    (fun p hp => (hClear p hp).subbox_left (G.roomNested tag))

end ContinuousRectangleTilings

