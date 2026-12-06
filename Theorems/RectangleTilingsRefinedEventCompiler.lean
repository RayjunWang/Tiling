import Theorems.RectangleTilingsRefinedPhysicalEventStage
import Theorems.RectangleTilingsStartingCutPartition
import Theorems.RectangleTilingsSelectedStartingCollarStage
import Theorems.RectangleTilingsStartingStreamGuard
import Theorems.RectangleTilingsNativeForeignClearance

/-! Compile ordinary periods and actual direct starting collars into one birth stage. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- Compile the ordinary positive cuts and all selected direct collars,
then assemble them on the exact original physical inventory. The projected
exterior and periodic/auxiliary covers are separate genuine positive
inputs. No positive four-dimensional cut certificate is supplied. -/
theorem exists_refinedEventCompiler_four_with_provenance {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) (guard : ℤ) (hg : 0 ≤ guard) :
    ∃ minimum lower upper ordinaryUpper width aperture : ℕ, ∃ need : ℕ → Fin 3 → ℕ,
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryUpper ∧ floor ≤ width ∧ 0 < aperture ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
      ∀ {ι : Type} (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationary : Finset (Site 3)) (scale bound clear collarMargin : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := physicalBandPunctures S movie start height level len F ∪
        extrudedRegion movie start height stationary
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3)) (count : T → ℕ)
        (atoms : ∀ t, Fin (count t) → Atom P),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let arrays (z : T) := arrayRowBase movie scale (atoms z)
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ z : T, arrays z ⊆ arena z) →
      (∀ z j, (atoms z j).height = (z.val - start).toNat) →
      (∀ z, Pairwise fun j k => Disjoint (arrayFootprint movie (atoms z j) scale).finsetCells
        (arrayFootprint movie (atoms z k) scale).finsetCells) →
      (∀ z, CohortCoreCover M minimum (core z)) →
      (∀ z, AuxiliaryBasePrimitiveCover M ordinaryUpper bound (arena z \ arrays z)) →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      FiniteRegionTiling (deleteAxisPalette P movie) ((B.finsetCells \ parked) \
        Finset.univ.biUnion (Sum.elim arena direct)) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top upper (Fintype.card (T ⊕ D) * max bound 2) true ports,
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, ((atoms z j).tile, (atoms z j).anchor) ∈ inventory.carriers ∧
          inventory.atom ((atoms z j).tile, (atoms z j).anchor) = atoms z j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = atoms z j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨lo, uo, width, hLo, hUo, hWidth, hFloor, buildOrdinary⟩ :=
    hP.exists_jointCompiledLiteralCohorts_four M hM movie floor guard hg
  obtain ⟨ld, ud, wD, aperture, need, hLd, hUd, _, hWide, hAp, hNeed, hNeedEq, buildDirect⟩ :=
    StartingColumnCollar.exists_directStartingStage_from_selectedWidths_four hP M hM width guard hg
  obtain ⟨prefill, hPrefill, close⟩ := exists_close_refinedPhysicalEventStage_four_with_provenance hP M movie hM
  let minimum := max lo prefill
  let lower := max minimum ld
  let upper := max uo (max ud (wD + M))
  have hLM : lo ≤ minimum := le_max_left _ _
  have hPM : prefill ≤ minimum := le_max_right _ _
  have hLL : minimum ≤ lower := le_max_left _ _
  have hDL : ld ≤ lower := le_max_right _ _
  have hOU : uo ≤ upper := le_max_left _ _
  have hDU : ud ≤ upper := (le_max_left _ _).trans (le_max_right _ _)
  have hBU : wD + (M : ℕ) ≤ upper := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨minimum, lower, upper, uo, width, aperture, need, hLo.trans_le hLM, hLd.trans_le hDL,
    hUo.trans_le hOU, hUo, hFloor, hAp, hNeed, hNeedEq, ?_⟩
  intro ι S B start height level len anchor side f L stationary scale bound clear collarMargin top T D A F carrier parked physical
    hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear C core count atoms input arena direct arrays
    hRead hDirectFit hFoot hSizes hCut hApart hArrays hHeights hArrayDisj hCore hAux hInside hPair hExterior hGuardGeom
  let owner : T ⊕ D → T := Sum.elim id (fun t => slotCut S level len start top t.val)
  have ho (z : T) : start + (lo : ℤ) ≤ z.val ∧ z.val + (uo : ℤ) ≤ top := by
    have hh := hCut z
    have hx := Int.ofNat_le.mpr (hLM.trans hLL)
    have hy := Int.ofNat_le.mpr hOU
    exact ⟨by omega, by omega⟩
  obtain ⟨O, hOWidth, hOGuard⟩ := buildOrdinary start height scale bound Subtype.val input core count atoms ho
    (fun z v h => hPair (fun e => h (Sum.inl.inj e))) hApart hArrays hHeights hArrayDisj
    (fun z => (hCore z).weakenWidth hLM) hAux
  have hd (t : D) : start + (ld : ℤ) ≤ (owner (.inr t)).val ∧ (owner (.inr t)).val + (ud : ℤ) ≤ top := by
    have hh := hCut (owner (.inr t))
    have hx := Int.ofNat_le.mpr hDL
    have hy := Int.ofNat_le.mpr hDU
    exact ⟨by omega, by omega⟩
  choose E hCountD hDWidth hDEnds hOwn hDGuard hCharge hX using fun t : D =>
    buildDirect (C t).anchor (C t).reflected (C t).footprintWidth (C t).carrierWidth (C t).collarWidth
      (C t).extensionWidth B clear collarMargin movie start (owner (.inr t)).val height scale
      (hDirectFit t).1 (hDirectFit t).2 (hFoot t) (hSizes t) (hd t).1 (hd t).2
  let piece : T ⊕ D → Finset (Site 3) := Sum.elim input (fun t => (C t).directInput)
  let size : T ⊕ D → ℕ := Sum.elim count (fun _ => 0)
  let array : ∀ p, Fin (size p) → Atom P := fun p => p.casesOn atoms (fun _ => Fin.elim0)
  let X : ∀ p, LiteralCohortStageCertificate P M movie scale upper (max bound 2) start (owner p).val height
      (Sum.elim arena direct p) (piece p) (array p) := fun p =>
    p.casesOn (fun z => (O z).toStageCertificate.widenLimits hOU (le_max_left _ _))
      (fun t => (E t).widenLimits hBU (le_max_right _ _))
  have hY (t : D) : (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1 := by
    have h := (hSizes t 1).2.2
    change (C t).footprintWidth 1 + (C t).collarWidth 0 + collarMargin ≤ (C t).carrierWidth 1 at h
    omega
  have hZ (t : D) : (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2 := by
    have h := (hSizes t 2).2.2
    change (C t).footprintWidth 2 + (C t).collarWidth 1 + collarMargin ≤ (C t).carrierWidth 2 at h
    omega
  have hPieces := refined_startingCut_prefix_eq S level len start top F carrier C hRead hY hZ
  have hW : ∀ p t j, j ≠ (X p).streams.normal t →
      (width : ℤ) ≤ ((X p).streams.box t).upper j - ((X p).streams.box t).lower j := by
    rintro (z | d) t j hj
    · exact hOWidth z t j hj
    · exact (Int.ofNat_le.mpr hWide).trans (hDWidth d t j hj)
  have hHalo (d : D) (t : Fin (E d).streams.count) :=
    hGuardGeom d ((E d).streams.footprint t) ((E d).footprint_subset_arena t)
      ((E d).streams.footprint_pos t) (hX d t)
  have hCross {p : T ⊕ D} (d : D) (i : Fin (X p).streams.count) (j : Fin (E d).streams.count)
      (hp : p ≠ .inr d) : ((X p).streams.footprint i).SeparatedBy ((E d).streams.footprint j) guard := by
    apply HalfOpenLatticeBox.separatedBy_of_avoids_guardNeighborhood _ _ (Sum.elim arena direct p) guard hg
      ((X p).streams.footprint_pos i) ((E d).streams.footprint_pos j) ((X p).footprint_subset_arena i)
    cases p with
    | inl z => exact (hHalo d j).1 z
    | inr t => exact (hHalo d j).2 t (fun e => hp (congrArg Sum.inr e))
  have hProtection : Pairwise fun p q : Σ t, Fin (X t).streams.count =>
      ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard := by
    rintro ⟨p | p, i⟩ ⟨q | q, j⟩ hn
    · exact hOGuard (show (⟨p, i⟩ : Σ z : T, Fin (O z).exports.cover.count) ≠ ⟨q, j⟩ from
        fun h => hn (congrArg (fun t : Σ z : T, Fin (O z).exports.cover.count =>
          (⟨Sum.inl t.1, t.2⟩ : Σ v : T ⊕ D, Fin (X v).streams.count)) h))
    · exact hCross q i j (Sum.inl_ne_inr)
    · exact HalfOpenLatticeBox.SeparatedBy.symm (hCross (p := .inl q) p j i Sum.inl_ne_inr)
    · by_cases h : p = q
      · subst q
        exact hDGuard p (fun he => hn (by cases he; rfl))
      · exact hCross q i j (fun e => h (Sum.inr.inj e))
  obtain ⟨inventory, streams, hW', hG', hReadArray, hEvery, hOrigin, hPositive⟩ := close S start height level len anchor side f L B.finsetCells
    stationary scale upper (max bound 2) hCarrier hCarrierFit hStat hStatClear hPer
    (fun p hp hlen hl ht => by
      have h := hMargins p hp hlen hl ht
      have hh := Int.ofNat_le.mpr hPM
      exact ⟨hPM.trans h.1, by omega⟩)
    hScale hHeight owner (Sum.elim arena direct) piece size array X width guard hPieces hInside hPair hExterior hW hProtection
  refine ⟨_, inventory, streams, hW', hG', (fun z j => hReadArray (.inl z) j), ?_, ?_, hPositive⟩
  · intro p hp
    obtain ⟨z | d, j, he⟩ := hEvery p hp
    · exact ⟨z, j, he⟩
    · exact Fin.elim0 j
  · intro t
    obtain ⟨p, _, _, _, hCutPort, hScope⟩ := hOrigin t
    let scope : T ⊕ D → Finset (Site 3) := Sum.elim (fun z => arena z \ arrays z) direct
    have hSub (c : T ⊕ D) : scope c ⊆ Sum.elim arena direct c := by
      cases c
      · exact Finset.sdiff_subset
      · exact Finset.Subset.rfl
    have hFit : (streams.footprint t).finsetCells ⊆ scope p := by
      cases p
      · exact hScope
      · exact hScope.trans Finset.sdiff_subset
    have hTime : Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) p ≤
        (streams.box t).lower movie := by
      cases p <;> exact hCutPort
    refine ⟨p, ⟨hTime, hFit⟩, ?_⟩
    intro q hq
    by_contra hn
    obtain ⟨x, hx⟩ := streams.footprint_nonempty t
    exact Finset.disjoint_left.mp (hPair hn) ((hSub q) (hq.2 hx)) ((hSub p) (hFit hx))

theorem exists_refinedEventCompiler_four_with_readback {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) (guard : ℤ) (hg : 0 ≤ guard) :
    ∃ minimum lower upper ordinaryUpper width aperture : ℕ, ∃ need : ℕ → Fin 3 → ℕ,
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryUpper ∧ floor ≤ width ∧ 0 < aperture ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
      ∀ {ι : Type} (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationary : Finset (Site 3)) (scale bound clear collarMargin : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := physicalBandPunctures S movie start height level len F ∪
        extrudedRegion movie start height stationary
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3)) (count : T → ℕ)
        (atoms : ∀ t, Fin (count t) → Atom P),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let arrays (z : T) := arrayRowBase movie scale (atoms z)
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ z : T, arrays z ⊆ arena z) →
      (∀ z j, (atoms z j).height = (z.val - start).toNat) →
      (∀ z, Pairwise fun j k => Disjoint (arrayFootprint movie (atoms z j) scale).finsetCells
        (arrayFootprint movie (atoms z k) scale).finsetCells) →
      (∀ z, CohortCoreCover M minimum (core z)) →
      (∀ z, AuxiliaryBasePrimitiveCover M ordinaryUpper bound (arena z \ arrays z)) →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      FiniteRegionTiling (deleteAxisPalette P movie) ((B.finsetCells \ parked) \
        Finset.univ.biUnion (Sum.elim arena direct)) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top upper (Fintype.card (T ⊕ D) * max bound 2) true ports,
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, ((atoms z j).tile, (atoms z j).anchor) ∈ inventory.carriers ∧
          inventory.atom ((atoms z j).tile, (atoms z j).anchor) = atoms z j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = atoms z j) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  obtain ⟨minimum, lower, upper, ordinaryUpper, width, aperture, need, hMin, hL, hU, hOrd, hW, hA, hNeed,
    hNeedEq, run⟩ := exists_refinedEventCompiler_four_with_provenance hP M movie hM floor guard hg
  refine ⟨minimum, lower, upper, ordinaryUpper, width, aperture, need, hMin, hL, hU, hOrd, hW, hA, hNeed, hNeedEq, ?_⟩
  intro ι S B start height level len anchor side f L stationary scale bound clear collarMargin top T D A F carrier parked physical
    hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear C core count atoms input arena direct arrays
    hRead hDirectFit hFoot hSizes hCut hApart hArrays hHeights hArrayDisj hCore hAux hInside hPair hExterior hGuardGeom
  obtain ⟨ports, inventory, streams, hWidths, hGuard, hAtoms, hEvery, _, hPositive⟩ :=
    run S B start height level len anchor side f L stationary scale bound clear collarMargin
      hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear C core count atoms
      hRead hDirectFit hFoot hSizes hCut hApart hArrays hHeights hArrayDisj hCore hAux hInside hPair hExterior hGuardGeom
  exact ⟨ports, inventory, streams, hWidths, hGuard, hAtoms, hEvery, hPositive⟩

theorem exists_refinedEventCompiler_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) (guard : ℤ) (hg : 0 ≤ guard) :
    ∃ minimum lower upper ordinaryUpper width aperture : ℕ, ∃ need : ℕ → Fin 3 → ℕ,
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryUpper ∧ floor ≤ width ∧ 0 < aperture ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
      ∀ {ι : Type} (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationary : Finset (Site 3)) (scale bound clear collarMargin : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := physicalBandPunctures S movie start height level len F ∪
        extrudedRegion movie start height stationary
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3)) (count : T → ℕ)
        (atoms : ∀ t, Fin (count t) → Atom P),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let arrays (z : T) := arrayRowBase movie scale (atoms z)
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ z : T, arrays z ⊆ arena z) →
      (∀ z j, (atoms z j).height = (z.val - start).toNat) →
      (∀ z, Pairwise fun j k => Disjoint (arrayFootprint movie (atoms z j) scale).finsetCells
        (arrayFootprint movie (atoms z k) scale).finsetCells) →
      (∀ z, CohortCoreCover M minimum (core z)) →
      (∀ z, AuxiliaryBasePrimitiveCover M ordinaryUpper bound (arena z \ arrays z)) →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      FiniteRegionTiling (deleteAxisPalette P movie) ((B.finsetCells \ parked) \
        Finset.univ.biUnion (Sum.elim arena direct)) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top upper (Fintype.card (T ⊕ D) * max bound 2) true ports,
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, ((atoms z j).tile, (atoms z j).anchor) ∈ inventory.carriers ∧
          inventory.atom ((atoms z j).tile, (atoms z j).anchor) = atoms z j) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  obtain ⟨minimum, lower, upper, ordinaryUpper, width, aperture, need, hMin, hL, hU, hOrd, hW, hA, hNeed,
    hNeedEq, run⟩ := exists_refinedEventCompiler_four_with_readback hP M movie hM floor guard hg
  refine ⟨minimum, lower, upper, ordinaryUpper, width, aperture, need, hMin, hL, hU, hOrd, hW, hA, hNeed, hNeedEq, ?_⟩
  intro ι S B start height level len anchor side f L stationary scale bound clear collarMargin top T D A F carrier parked physical
    hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear C core count atoms input arena direct arrays
    hRead hDirectFit hFoot hSizes hCut hApart hArrays hHeights hArrayDisj hCore hAux hInside hPair hExterior hGuardGeom
  obtain ⟨ports, inventory, streams, hWidths, hGuard, hAtoms, _, hPositive⟩ :=
    run S B start height level len anchor side f L stationary scale bound clear collarMargin
      hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear C core count atoms
      hRead hDirectFit hFoot hSizes hCut hApart hArrays hHeights hArrayDisj hCore hAux hInside hPair hExterior hGuardGeom
  exact ⟨ports, inventory, streams, hWidths, hGuard, hAtoms, hPositive⟩

end ContinuousRectangleTilings.LiteralCohortTags
