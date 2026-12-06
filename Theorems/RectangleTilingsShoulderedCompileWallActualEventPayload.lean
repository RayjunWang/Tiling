import Theorems.RectangleTilingsActualEventArenaGeometry
import Theorems.RectangleTilingsActualTwoSidedCohortPayload
import Theorems.RectangleTilingsShoulderedWallRefinedEventCompiler

/-! Compile one positive literal periodic event from the exact guarded projected solver and per-cut payloads. -/
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- The projected solver receives the charge of its exact guarded
complement, derived here from the original final slice and cut charges.
All upper arrays are the chosen physical arrays in their literal rooms. -/
theorem exists_shoulderedCompileWallActualEventPayload_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (width : ℕ) (hWidth : 0 < width)
    (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hg : 0 ≤ guard) :
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (radius : ℤ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < radius ∧ 2 * radius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
      ∀ {ι : Type} (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationary late : Finset (Site 3))
        (scale bound clear collarMargin buffer arrayBound arrayGap arraySpace : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := physicalBandPunctures S movie start height level len F ∪
        extrudedRegion movie start height stationary
      (∀ p ∈ S, 0 < len p ∧ level p < top ∧ start < level p + (len p : ℤ)) →
      (∀ p ∈ S, (A p).Partitions) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3))
        (path : Slot S level len start top → Finset (Site 3)) (omitted : ↥S → Finset (Site 3))
        (room : T → HalfOpenLatticeBox 3),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      ∀ (X : ∀ z : T, PhysicalCohortArrayPattern P M movie (input z) (room z) scale arrayGap
        (z.val - start).toNat arrayBound),
      let arrays (z : T) := (X z).region
      let Q := deleteAxisPalette P movie
      let rawResidual := B.finsetCells \ ((stationary ∪ late) ∪ Finset.univ.biUnion omitted)
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ z : T, (room z).finsetCells ⊆ core z) →
      (∀ z, CohortCoreCover M minimum (core z)) →
      ∀ (H : ∀ z, ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat buffer
        (2 * bound) radius arraySpace (arena z) (fun p => arrayFootprint movie ((X z).array p) scale)),
      (∀ z p, let j := (H z).normal p
        ((max buffer arraySpace : ℕ) : ℤ) ≤ ((H z).box p).lower j - B.lower j ∨
        ((max buffer arraySpace : ℕ) : ℤ) ≤ B.upper j - ((H z).box p).upper j) →
      (∀ d k, ((C d).collarWidth k : ℤ) + 2 * ((max buffer arraySpace : ℕ) : ℤ) ≤
        B.upper (StartingColumnCollar.normal k) - B.lower (StartingColumnCollar.normal k)) →
      buffer ≤ collarMargin →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      Finset.univ.biUnion core = (Finset.univ.biUnion path) ∪ late →
      Finset.univ.biUnion omitted =
        ((S.biUnion fun p => (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)) ∪
          Finset.univ.biUnion path) ∪ Finset.univ.biUnion (fun t => (C t).directCore) →
      finiteRegionCharge Q (B.finsetCells \ parked) = 0 →
      (∀ z, finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0) →
      (finiteRegionCharge Q rawResidual = 0 → FiniteRegionTiling Q rawResidual) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top (width + M) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports,
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
          inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) buffer arraySpace guard) ∧
        (∀ t,
          (∃ z p, let j := (H z).normal p
            streams.normal t = movie.succAbove j ∧
            ((H z).box p).lower j ≤ (streams.box t).lower (movie.succAbove j) ∧
            (streams.box t).upper (movie.succAbove j) ≤ ((H z).box p).upper j ∧
            (streams.box t).lower (movie.succAbove j) ≡ ((H z).box p).lower j [ZMOD (M : ℤ)] ∧
            (streams.footprint t).finsetCells ⊆ arena z \ arrays z ∧
            (∀ q, (streams.footprint t).SeparatedBy (arrayFootprint movie ((X z).array q) scale) (arraySpace : ℤ))) ∨
          (∃ (d : D) (k : Fin 2), let j := StartingColumnCollar.normal k
            streams.normal t = movie.succAbove j ∧
            (streams.box t).lower (movie.succAbove j) = ((C d).face k).lower j ∧
            (streams.box t).upper (movie.succAbove j) = ((C d).face k).upper j ∧
            (streams.footprint t).finsetCells ⊆ (C d).directBase ∧
            (streams.footprint t).SeparatedBy (C d).original.footprint (clear : ℤ))) ∧
        Disjoint ports physical ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need, hMin, hLo, hUp, hOrd, hTransverse,
    hAper, hRadius, hTransWidth, hNeed, hNeedEq, build⟩ := exists_shoulderedWallRefinedEventCompiler_four hP M movie hM width hWidth retile guard hg
  refine ⟨minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, radius, need, hMin, hLo, hUp, hOrd, hTransverse,
    hAper, hRadius, hTransWidth, hNeed, hNeedEq, ?_⟩
  intro ι S B start height level len anchor side f L stationary late scale bound clear collarMargin buffer arrayBound arrayGap arraySpace
    top T D A F carrier parked physical hMeet hParts hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear
    C core path omitted room input arena direct X arrays Q rawResidual hRead hDirectFit hFoot hSizes hCut hApart
    hRoom hCore H hPrimFar hDirectFar hBuM hInside hPair hCoreUnion hOmit hFinal hRaw hProjected hGuardGeom
  have hQ : ContinuousRectangleTilings.TwoAxisCondition Q := hP.deleteAxisPalette movie
  have hQM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hR
    exact hM U hu (movie.succAbove j)
  have hCY (t : D) : (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1 :=
    ((hSizes t 1).2.2).trans' (Nat.le_add_right _ _)
  have hCZ (t : D) : (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2 :=
    ((hSizes t 2).2.2).trans' (Nat.le_add_right _ _)
  have hPeriods (t : D) (k : Fin 2) : (M : ℕ) ∣ (C t).collarWidth k := by
    fin_cases k
    · exact (hSizes t 1).2.1
    · exact (hSizes t 2).2.1
  have hF (p : ι) (hp : p ∈ S) : F p ⊆ carrier p := (hParts p hp).footprint_inCarrier
  have hSlots (z : T) := group_slot_raw_trimmed_pairwise S level len start top z F carrier C hF hCarrier hRead hCY hCZ
  have hCompiledZero : finiteRegionCharge Q ((B.finsetCells \ parked) \ Finset.univ.biUnion (Sum.elim arena direct)) = 0 :=
    refinedCompilerExterior_charge_zero_of_finalSlice hQ M hQM S level len start top F carrier
      (B.finsetCells \ parked) minimum C core hCore hFinal hRaw hRead hPeriods hCY hCZ
      (fun z => (hSlots z).1) (fun z => (hSlots z).2) hApart hInside hPair
  have hExteriorEq : rawResidual = (B.finsetCells \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) :=
    actualEventResidual_eq_compilerResidual S start height level len anchor side f L B.finsetCells stationary late
      hMeet (fun p hp j => (hPer p hp j).1) C core path omitted hRead hCY hCZ hCoreUnion hOmit
  have hQTile := hProjected (hExteriorEq.symm ▸ hCompiledZero)
  have hTile : FiniteRegionTiling Q ((B.finsetCells \ parked) \ Finset.univ.biUnion (Sum.elim arena direct)) :=
    hExteriorEq ▸ hQTile
  exact build S B start height level len anchor side f L stationary scale bound clear collarMargin buffer arraySpace
    hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear C core (fun z => (X z).count)
    (fun z => (X z).array) hRead hDirectFit hFoot hSizes hCut hApart
    (fun z => (X z).region_subset_room.trans ((hRoom z).trans Finset.subset_union_right))
    (fun z => (X z).height)
    (fun z _ _ h => ((X z).separated _ _ h).disjoint_finsetCells (Int.natCast_nonneg arrayGap))
    hCore H hPrimFar hDirectFar hBuM hInside hPair hTile hGuardGeom

end ContinuousRectangleTilings.LiteralCohortTags
