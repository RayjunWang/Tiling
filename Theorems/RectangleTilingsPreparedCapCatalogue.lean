import Theorems.RectangleTilingsActualDirectionalPrepared
import Theorems.RectangleTilingsSpacedCapCatalogueAssembly
import Theorems.RectangleTilingsSpacedCapRosterCharge

/-! Run the count-first literal cap compiler on the actual spaced roster.
This keeps the true neutral stock separate until the positive cap is read back. -/

set_option autoImplicit false
set_option maxHeartbeats 18500000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ProjectedRodExterior StationaryColumnCollar ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

abbrev capRosterCount := 2 * K + 3 + (M : ℕ)

abbrev capFixedEnds (D : HalfOpenLatticeBox 3) (j : Fin 3) : Finset ℤ :=
  {D.lower j, D.upper j}

include V in
theorem exists_positiveCapCatalogue_of_roster
    {owner : Type} (keys : Finset owner) (stock : owner → HalfOpenLatticeBox 3)
    (C : SpacedPeriodicEnclosureRoster keys (projectedLatticeBox A movie) stock
      (capFixedEnds (projectedLatticeBox A movie)) M L.wideCap.collarMargin L.wideCap.spacing
      (capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays))
    (emitting : owner → Bool)
    (hCount : keys.card ≤ capRosterCount (K := K) (M := M) + L.D.capArrays)
    (hStock : ∀ p ∈ keys, ∀ j,
      ((max 1
        (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet) : ℕ) : ℤ) ≤
        (stock p).upper j - (stock p).lower j)
    (hEmittingWall : ∀ p ∈ keys, emitting p = true → ∀ j,
      (U.cap.capPad : ℤ) ≤ (stock p).upper j - (stock p).lower j)
    (hThin : ∀ p ∈ keys, emitting p = true → ∀ j,
      (2 * max U.cap.capGuard U.cap.aperture : ℕ) + 2 * (U.cap.aperture : ℤ) + 2 * (M : ℤ) ≤
        (stock p).upper j - (stock p).lower j)
    (hFace : ∀ p ∈ keys, emitting p = true → ∀ j, ∃ b : Bool, (j, b) ∈ availableFaces (C.outer p) (stock p))
    (hNeutral : ∀ p ∈ keys, emitting p = false → ∃ i j : Fin 3, i ≠ j ∧
      (M : ℤ) ∣ (stock p).upper i - (stock p).lower i ∧
      (M : ℤ) ∣ (stock p).upper j - (stock p).lower j)
    (hSpan : ∀ p ∈ keys, NonspanningTwo (projectedLatticeBox A movie) (C.outer p))
    (hPair : (keys : Set owner).Pairwise fun p q => (C.outer p).SeparatedBy (C.outer q)
      ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ))
    (hCharge : finiteRegionCharge (periodPalette M) ((projectedLatticeBox A movie).finsetCells \
      keys.biUnion (fun p => (stock p).finsetCells)) = 0)
    (reserved : Finset (Site 3)) (hReserved : reserved ⊆ keys.biUnion fun p => (stock p).finsetCells)
    (hNeutralStock : FiniteRegionTiling P (extrudedRegion movie (A.upper movie - (top : ℤ)) top
      ((keys.biUnion fun p => (stock p).finsetCells) \ reserved))) :
    ∃ D : SpacedPeriodicEnclosureRoster.PositiveCapCatalogue (P := P) (M := M)
      (I := keys) (B := projectedLatticeBox A movie) (X := stock) movie (A.upper movie - (top : ℤ)) top
      U.cap.aperture U.cap.capPad L.far L.wideCap.pairGap U.cap.capGuard (max L.cap.space L.lookReach) L.D.capPorts reserved,
      ∀ p r, r ∈ keys → emitting r = false → (D.ports.footprint p).SeparatedBy (C.outer r) 0 := by
  let D := projectedLatticeBox A movie
  let capCount := capRosterCount (K := K) (M := M)
  let budget := capWideLevelBound capCount L.D.capArrays
  let stockCutoff := capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet
  let late := max L.wideCap.pairGap L.cap.space
  let space := max L.cap.space L.lookReach
  let start := A.upper movie - (top : ℤ)
  have hScalars := CapWideLayout.choose_core_bounds M U.cap.aperture U.cap.capGuard L.ordinary.mesh L.cap.space
    L.far capCount L.D.capArrays L.D.capPorts (max L.cap.arrayGap L.cap.space) (max stockCutoff L.lookReach)
  rw [← L.wideCap_eq] at hScalars
  obtain ⟨hGuard, hPairLo, hCorePos, hStride, hCoreStride, hStrideM, hStrideSpace, _⟩ := hScalars
  have hMarginScalars := CapWideLayout.choose_collar_bounds M U.cap.aperture U.cap.capGuard L.ordinary.mesh L.cap.space
    L.far capCount L.D.capArrays L.D.capPorts (max L.cap.arrayGap L.cap.space) (max stockCutoff L.lookReach)
  rw [← L.wideCap_eq] at hMarginScalars
  have hFarMargin : L.far ≤ L.wideCap.collarMargin := hMarginScalars.2.1
  have hSpaceMargin : space ≤ L.wideCap.collarMargin := max_le hMarginScalars.1
    ((le_max_right _ _).trans L.wide_cap_shoulder)
  have hSpaceLate : space ≤ late := max_le (le_max_right _ _)
    (L.wide_cap_pair_legacy.trans (le_max_left _ _))
  have hReachE : L.wideCap.collarMargin + endpointAvoidanceWidth budget M L.wideCap.spacing = L.wideCap.reach := by
    rw [L.wideCap_eq] <;> rfl
  have hFarLarge := L.wide_cap_far_reach
  have hDSize (j : Fin 3) : (L.wideCap.spacing : ℤ) + 2 * (L.wideCap.reach : ℤ) + 2 * (L.cap.space : ℤ) ≤
      D.upper j - D.lower j := by
    change _ ≤ A.upper (movie.succAbove j) - A.lower (movie.succAbove j)
    have h := (Int.ofNat_le.mpr
      (L.wide_cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans (V.ambient (movie.succAbove j))
    exact_mod_cast h
  have hSpacingPos : 0 < L.wideCap.spacing := by
    rw [← hStrideSpace]
    exact Nat.mul_pos hStride (Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right M.pos))
  have hSpanPos (j : Fin 3) : D.lower j < D.upper j := by
    have h := hDSize j
    have hPos := Int.ofNat_lt.mpr hSpacingPos
    have hR := Int.natCast_nonneg L.wideCap.reach
    have hC := Int.natCast_nonneg L.cap.space
    omega
  have hAllPos (p : owner) (hp : p ∈ keys) (j : Fin 3) : (stock p).lower j < (stock p).upper j := by
    exact sub_pos.mp ((Int.ofNat_lt.mpr (Nat.zero_lt_one.trans_le (le_max_left _ _))).trans_le (hStock p hp j))
  have hNames (j : Fin 3) : D.lower j ∈ capFixedEnds D j ∧ D.upper j ∈ capFixedEnds D j := by
    simp [capFixedEnds]
  have hPairPos : (keys : Set owner).Pairwise fun p q => (C.outer p).SeparatedBy (C.outer q) 1 :=
    fun _ hp _ hq hn => (hPair hp hq hn).lower_gap (by
      have hg : (1 : ℤ) + 8 * (L.ordinary.mesh : ℤ) ≤ late := by
        exact_mod_cast hPairLo.trans (le_max_left L.wideCap.pairGap L.cap.space)
      omega)
  have hOuterDisj : (keys : Set owner).PairwiseDisjoint fun p => (C.outer p).finsetCells :=
    fun _ hp _ hq hn => (hPairPos hp hq hn).disjoint_finsetCells (by norm_num)
  have hShort : U.cap.capPad ≤ L.wideCap.spacing := by
    have hMult : L.wideCap.stride ≤ L.wideCap.stride * (capWideChartFat M capCount L.D.capArrays + (M : ℕ)) :=
      Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right M.pos))
    exact L.wide_cap_core_pad.trans (hCoreStride.trans (hMult.trans_eq hStrideSpace))
  have hCoreCharge := C.core_period_zero hOuterDisj hCharge
  have hSpace' : (L.wideCap.stride : ℤ) * ((capWideChartFat M capCount L.D.capArrays : ℕ) + (M : ℤ)) ≤ L.wideCap.spacing := by
    exact_mod_cast hStrideSpace.le
  let build := exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps M budget
  obtain ⟨H, hWide, hCut⟩ := build.choose_spec.choose_spec.2 C L.wideCap.coreWidth L.wideCap.stride
    (Int.ofNat_le.mpr hStride) (Int.ofNat_le.mpr hCoreStride) hStrideM hSpace' hNames hSpanPos hAllPos hSpan hPairPos hCoreCharge
  have hCoverSub : cohortCommonExterior D keys C.outer ⊆ D.finsetCells := Finset.sdiff_subset
  have hWalls := H.normalWallMargins_of_cut_gaps D C.levels hCorePos hCoverSub hWide
    (fun j => ⟨C.keep_fixed j (hNames j).1, C.keep_fixed j (hNames j).2⟩) hCut
  have hPadPos := U.cap_aperture_pos.trans_le ((le_max_left _ _).trans U.cap_recoding_pad)
  have hFarPos := hPadPos.trans_le L.farCap
  have hSplitRoom (j : Fin 3) : 2 * (L.far : ℤ) +
      2 * ((max (max U.cap.capPad U.cap.capPad) L.far : ℕ) : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j := by
    rw [max_self, max_eq_right L.farCap]
    have hr := hDSize j
    have hf : (3 : ℤ) * L.far + 4 * (M : ℤ) ≤ L.wideCap.reach := by exact_mod_cast hFarLarge
    have hs := Int.natCast_nonneg L.wideCap.spacing
    have hc := Int.natCast_nonneg L.cap.space
    have h0 := Int.natCast_nonneg L.far
    omega
  obtain ⟨H', hTrans, hWall, hNormal⟩ := H.exists_wideCapNormalSplit D U.cap.capPad U.cap.capPad L.far
    M.pos hCorePos hPadPos hFarPos hWide L.wide_cap_core_pad L.wide_cap_core_pad hWalls hCoverSub hSplitRoom
  have hCoreOut : 0 < H'.count := by
    obtain ⟨chart, _, _⟩ := C.exists_fatCoreChart hNames hSpanPos hAllPos hSpan hPairPos L.wideCap.spacing le_rfl
    let u := (chart.cell chart.root).lower
    have hCell : u ∈ (chart.cell chart.root).finsetCells := ((chart.cell chart.root).mem_finsetCells_iff u).mpr
      (fun j => ⟨le_rfl, sub_pos.mp ((Int.ofNat_lt.mpr hSpacingPos).trans_le (chart.width chart.root j))⟩)
    have hV := chart.cell_subset chart.root hCell
    have hUnion : u ∈ Finset.univ.biUnion (fun q => (H'.box q).finsetCells) := H'.cover.symm ▸ hV
    obtain ⟨p, _, _⟩ := Finset.mem_biUnion.mp hUnion
    exact Nat.zero_lt_of_lt p.isLt
  have hCutover : max stockCutoff (2 * U.cap.aperture + (M : ℕ)) ≤ top :=
    max_le (U.wide_cap_cutoff_top.trans V.top_le) (U.cap_outlet_time.trans V.top_le)
  have hCollarThickness :
      max (stockCutoff : ℤ)
        (3 * (max late (max U.cap.capGuard U.cap.aperture) : ℕ) + 4 * (U.cap.aperture : ℤ) + 4 * (M : ℤ)) ≤
        L.wideCap.collarMargin := by
    have hG : max late (max U.cap.capGuard U.cap.aperture) = max late U.cap.aperture := by
      rw [← max_assoc, max_eq_left (hGuard.trans (le_max_left _ _))]
    rw [hG]
    exact max_le (Int.ofNat_le.mpr ((le_max_left _ _).trans L.wide_cap_shoulder)) (by
      exact_mod_cast L.wide_cap_collar_stock)
  obtain ⟨F, hShape, hEarly, hHelp, hCollarNest, hClear, hCollarPair, hInside, hTile⟩ :=
    C.exists_positive_spacedCapCollarCatalogue_four U.palette_twoAxis U.palette_period U.cap_aperture_pos U.primitive_cap_outlet
      emitting movie start top U.cap.capGuard late hCutover
      (fun p hp j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hStock p hp j))
      hThin hFace hNeutral hPair hCollarThickness
  have hCount' : Fintype.card (C.CollarKey emitting) + 2 * capWideCoreCount M capCount L.D.capArrays ≤ L.D.capPorts := by
    have hc := (C.collarKey_card_le emitting).trans (Nat.mul_le_mul_left 6 hCount)
    rw [Nat.add_comm]
    exact (Nat.add_le_add_left hc _).trans L.cap_port_budget
  refine C.exists_positiveCapCatalogue_four U.cap_aperture_pos U.primitive_cap_outlet movie start top
    U.cap.capPad L.far L.wideCap.pairGap U.cap.capGuard space L.D.capPorts L.wideCap.coreWidth
    (2 * capWideCoreCount M capCount L.D.capArrays) H' hCoreOut
    (fun p j hj => (Int.ofNat_le.mpr L.wide_cap_core_window).trans (hTrans p j hj))
    hCorePos hPadPos (fun p => ⟨hWall p, (hNormal p).1, (hNormal p).2⟩)
    (U.cap_outlet_time.trans V.top_le) hNames hShort (L.farCap.trans hFarMargin) hSpaceMargin hGuard ?_
    hOuterDisj emitting F hCount'
    hEmittingWall hAllPos hShape hEarly
    ?_ hCollarNest (fun f p hp => (hClear f p hp).lower_gap (Int.ofNat_le.mpr hSpaceLate))
    (fun _ _ h => (hCollarPair h).lower_gap (Int.ofNat_le.mpr (le_max_left _ _)))
    hInside hTile reserved hReserved hNeutralStock
  · intro j
    rw [hReachE]
    change _ ≤ D.upper j - D.lower j
    have hr := hDSize j
    have hf : (3 : ℤ) * L.far + 4 * (M : ℤ) ≤ L.wideCap.reach := by exact_mod_cast hFarLarge
    have hs := Int.natCast_nonneg L.wideCap.spacing
    have hc := Int.natCast_nonneg L.cap.space
    have h0 := Int.natCast_nonneg L.far
    omega
  · intro f
    have h := hHelp f
    have hL : (L.wideCap.pairGap : ℤ) ≤ late := Int.ofNat_le.mpr (le_max_left _ _)
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

