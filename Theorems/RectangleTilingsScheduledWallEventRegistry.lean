import Theorems.RectangleTilingsActualParkedEventAtlas
import Theorems.RectangleTilingsPositiveHeldRoomAtlas

/-! Assemble the exact ordinary-event station from all three actual sources. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped Classical

/-- The raw long-run reservations come from the already realized schedule,
not from a replacement obstacle list. A single extension of the standard
event mesh tiles their collars and those of the actual parked lanes. The
grouped held rooms retain exactly their positively checked complements. -/
theorem exists_scheduledWallEventRegistry_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      {ι η κ : Type} [DecidableEq ι] [Fintype η] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {original : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I original movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (C : Finset (PhysicalMovieEvent ι))
      (sub : EventInterval) (_hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
      (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
      (held : η → Finset (Site 3)) (heldAxis : η → Fin 3)
      (physicalMinimum physicalClearance mesh fat reach nativeGap laneWidth heldWidth : ℕ),
    let B := projectedLatticeBox A movie
    let Q := deleteAxisPalette P movie
    let run := ↥(W.eventAssignedRuns C)
    let ordinary := regularPhysicalMovieBandInventory I original movie kind sub
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let short := max heldWidth (max (W.expansion + 2 * grow + 2) (laneWidth + 2 * grow + 2))
    let rawRun (p : run) := W.eventRunBase p.val
    let rawClip (p : κ) := (clips p).footprint
    let laneMask := clipIndex.biUnion fun q => (rawClip q).finsetCells
    ∀ H : OrdinaryStationaryAtlas Q B 0 mesh fat heldWidth held heldAxis,
    minimum ≤ physicalMinimum → minimum ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    max W.expansion laneWidth + minimum ≤ reach →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (max W.expansion laneWidth : ℕ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    max minimum (4 * mesh) + W.expansion ≤ physicalClearance →
    (S.band C).width + bottom + top ≤ physicalClearance →
    1 + grow + grow + W.expansion + W.expansion ≤ physicalClearance →
    nativeGap + grow + W.expansion ≤ physicalClearance →
    (∀ p ∈ I, DirectionalHoleAdmissible A (original p) movie M physicalMinimum maxWidth physicalClearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (physicalClearance : ℤ)) →
    (∀ p ∈ clipIndex, (rawClip p).IsNestedIn B) →
    (∀ p ∈ clipIndex, ∀ j, (minimum : ℤ) ≤ (rawClip p).upper j - (rawClip p).lower j) →
    (∀ p ∈ clipIndex, ∀ j, ((rawClip p).lower j = B.lower j ∨ (minimum : ℤ) ≤ (rawClip p).lower j - B.lower j) ∧
      ((rawClip p).upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (rawClip p).upper j)) →
    (∀ p ∈ clipIndex, ∀ j, j ≠ (clips p).normal → (rawClip p).upper j - (rawClip p).lower j ≤ (laneWidth : ℤ)) →
    (∀ p ∈ clipIndex, ∃ helper : Fin 3, helper ≠ (clips p).normal ∧
      ((rawClip p).lower helper = B.lower helper ∨ 4 * (mesh : ℤ) ≤ (rawClip p).lower helper - B.lower helper) ∧
      ((rawClip p).upper helper = B.upper helper ∨ 4 * (mesh : ℤ) ≤ B.upper helper - (rawClip p).upper helper)) →
    ((clipIndex : Set κ).Pairwise fun p q => (rawClip p).SeparatedBy (rawClip q) (1 + 2 * (grow : ℤ))) →
    (∀ p : run, ∀ q, (rawRun p).SeparatedBy (H.box q) (1 + (grow : ℤ))) →
    (∀ p : run, ∀ q ∈ clipIndex, (rawRun p).SeparatedBy (rawClip q) (1 + 2 * (grow : ℤ))) →
    (∀ p q, q ∈ clipIndex → (H.box p).SeparatedBy (rawClip q) (1 + (grow : ℤ))) →
    (∀ v ∈ ordinary, ∀ p, (projectedLatticeBox (original v) movie).SeparatedBy (H.box p) (nativeGap : ℤ)) →
    (∀ v ∈ ordinary, ∀ q ∈ clipIndex,
      (projectedLatticeBox (original v) movie).SeparatedBy (rawClip q) ((nativeGap : ℤ) + (grow : ℤ))) →
    0 < nativeGap →
    let station := Sum.elim (fun p : run => (rawRun p).finsetCells)
      (Sum.elim held (fun p : ↥clipIndex => (rawClip p.val).finsetCells))
    ∃ atlas : WallPhaseAtlas B 0 mesh M fat reach,
    ∃ runNormal : run → Fin 3,
    ∃ X : WallEventAtlas Q atlas short station (Sum.elim runNormal (Sum.elim heldAxis (fun p : ↥clipIndex => (clips p.val).normal))),
      (∀ v ∈ ordinary, ∀ p, (projectedLatticeBox (original v) movie).SeparatedBy (X.box p) (nativeGap : ℤ)) ∧
      Fintype.card (run ⊕ (η ⊕ ↥clipIndex)) ≤ I.card + Fintype.card η + clipIndex.card ∧
      Finset.univ.biUnion station = W.eventRunStationary C ∪ (Finset.univ.biUnion held ∪ laneMask) ∧
      Disjoint (Finset.univ.biUnion held) laneMask ∧
      Finset.univ.biUnion held ∪ laneMask ⊆ B.finsetCells \
        ((ordinary.biUnion fun v => (projectedLatticeBox (original v) movie).finsetCells) ∪ W.eventRunStationary C) := by
  obtain ⟨runMin, hRunMin, buildRun⟩ := hP.exists_eventRunWallAtlas_three movie
  obtain ⟨clipMin, _, buildLanes⟩ := exists_actualParkedEventAtlas_three hP movie
  let minimum := max runMin clipMin
  have hmr : runMin ≤ minimum := le_max_left _ _
  have hml : clipMin ≤ minimum := le_max_right _ _
  refine ⟨minimum, hRunMin.trans_le hmr, ?_⟩
  intro M hM ι η κ _ _ A I original kind bottom top length gap countBound maxWidth oldExpansion oldA oldK
    S W C sub hSub clipIndex clips held heldAxis physicalMinimum physicalClearance mesh fat reach nativeGap laneWidth heldWidth
    B Q run ordinary grow short rawRun rawClip laneMask H hMin hMesh hFat hMP hFR hCap hReach hWalls hWide hPC
    hBand hPair hNS hGeom hSep hLaneNest hLanePos hLaneWall hLaneWidth hLaneHelp hLanePair hRH hRL hHL hOH hOL hGap station
  have hMeshPos := hRunMin.trans_le (hmr.trans hMesh)
  obtain ⟨atlas⟩ := exists_wallPhaseAtlas B 0 mesh M fat reach hMeshPos M.pos hCap hFR hWalls
  have hrReach : W.expansion + runMin ≤ reach :=
    (Nat.add_le_add (le_max_left _ _) hmr).trans hReach
  have hlReach : laneWidth + clipMin ≤ reach :=
    (Nat.add_le_add (le_max_right _ _) hml).trans hReach
  have hrWide (j : Fin 3) : (W.expansion : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j := by
    have h := hWide j
    have hm : (W.expansion : ℤ) ≤ ↑(max W.expansion laneWidth) := Int.ofNat_le.mpr (le_max_left _ _)
    omega
  have hlWide (j : Fin 3) : (laneWidth : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j := by
    have h := hWide j
    have hm : (laneWidth : ℤ) ≤ ↑(max W.expansion laneWidth) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  obtain ⟨own, E, hE, hECut, hEStep, hEShort, hEPair, hNative, hETile⟩ := buildRun M hM W C sub hSub
    physicalMinimum maxWidth physicalClearance mesh fat reach nativeGap atlas (hmr.trans hMin) (hmr.trans hMesh) hFat hMP
    hrReach ((Nat.add_le_add_right (max_le_max_right _ hmr) _).trans hPC) hBand hPair hNS hrWide hGeom hSep
  have hRawPos (p : run) (j : Fin 3) : (rawRun p).lower j < (rawRun p).upper j := by
    have hGeomP := hGeom p.val.val p.val.property.1
    have hIn := ((W.runFootprint p.val).geometry.contains_hole (movie.succAbove j))
    have hSize := hGeomP.minimum_width (movie.succAbove j)
    have hSmall := (Int.natCast_pos.mpr (hRunMin.trans_le (hmr.trans hMin))).trans_le hSize
    change _ ≤ (original p.val.val).lower (movie.succAbove j) ∧
      (original p.val.val).lower (movie.succAbove j) ≤ (original p.val.val).upper (movie.succAbove j) ∧ _ at hIn
    change (W.runFootprint p.val).reserve.lower (movie.succAbove j) <
      (W.runFootprint p.val).reserve.upper (movie.succAbove j)
    omega
  have hER (p : run) (j : Fin 3) (hj : j ≠ own p) :
      (paletteHalo (E p) 1).upper j - (paletteHalo (E p) 1).lower j ≤ ((W.expansion + 2 * grow + 2 : ℕ) : ℤ) := by
    push_cast
    exact hEShort p j hj
  let X₀ := WallEventAtlas.of_enclosures (A := atlas) rawRun E own hRawPos hE hECut hER hEPair hETile
  let X := X₀.with_width short ((le_max_left _ _).trans (le_max_right _ _))
  let Y₀ : WallEventAtlas Q atlas heldWidth held heldAxis := WallEventAtlas.of_regular H
  let Y := Y₀.with_width short (le_max_left _ _)
  let lanes (p : ↥clipIndex) := clips p.val
  obtain ⟨Z₀, hZStep⟩ := buildLanes M hM B 0 mesh fat reach laneWidth atlas lanes (hml.trans hMesh)
    hFat hMP hlReach hlWide (fun p => hLaneNest p.val p.property)
    (fun p j => (Int.ofNat_le.mpr hml).trans (hLanePos p.val p.property j))
    (fun p j => ⟨((hLaneWall p.val p.property j).1).imp_right ((Int.ofNat_le.mpr hml).trans ·),
      ((hLaneWall p.val p.property j).2).imp_right ((Int.ofNat_le.mpr hml).trans ·)⟩)
    (fun p => hLaneWidth p.val p.property) (fun p => hLaneHelp p.val p.property)
    (fun p q hn => hLanePair p.property q.property (fun h => hn (Subtype.ext h)))
  let Z := Z₀.with_width short ((le_max_right _ _).trans (le_max_right _ _))
  have heldZero (p : η) (j : Fin 3) : (H.box p).lower j - (Y.box p).lower j ≤ (0 : ℤ) ∧
      (Y.box p).upper j - (H.box p).upper j ≤ (0 : ℤ) := by
    change (H.box p).lower j - (H.box p).lower j ≤ (0 : ℤ) ∧
      (H.box p).upper j - (H.box p).upper j ≤ (0 : ℤ)
    simp
  have hXStep (p : run) (j : Fin 3) : (rawRun p).lower j - (X.box p).lower j ≤ (grow : ℤ) ∧
      (X.box p).upper j - (rawRun p).upper j ≤ (grow : ℤ) := hEStep p j
  have hXL (p : run) (q : ↥clipIndex) : (X.box p).SeparatedBy (Z.box q) 1 := by
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (hXStep p) (hZStep q)
    have he : (1 : ℤ) + grow + grow = 1 + 2 * (grow : ℤ) := by omega
    rw [he]
    exact hRL p q.val q.property
  have hXY (p : run) (q : η) : (X.box p).SeparatedBy (Y.box q) 1 := by
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (hXStep p) (heldZero q)
    simpa only [add_zero] using hRH p q
  have hYZ (p : η) (q : ↥clipIndex) : (Y.box p).SeparatedBy (Z.box q) 1 := by
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (heldZero p) (hZStep q)
    simpa only [add_zero] using hHL p q.val q.property
  let all := X.append (Y.append Z hYZ) (fun p => fun | .inl q => hXY p q | .inr q => hXL p q)
  have hAll (v : ι) (hv : v ∈ ordinary) (p : run ⊕ (η ⊕ ↥clipIndex)) :
      (projectedLatticeBox (original v) movie).SeparatedBy (all.box p) (nativeGap : ℤ) := by
    rcases p with p | (p | p)
    · exact hNative ⟨v, hv⟩ p
    · exact hOH v hv p
    · let F := projectedLatticeBox (original v) movie
      have hz (j : Fin 3) : F.lower j - F.lower j ≤ (0 : ℤ) ∧ F.upper j - F.upper j ≤ (0 : ℤ) := by simp
      apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ hz (hZStep p)
      simpa only [add_zero] using hOL v hv p.val p.property
  have hCard : Fintype.card (run ⊕ (η ⊕ ↥clipIndex)) ≤ I.card + Fintype.card η + clipIndex.card := by
    simp only [Fintype.card_sum, Fintype.card_coe]
    rw [show Fintype.card run = (W.eventAssignedRuns C).card from Fintype.card_coe _, Nat.add_assoc]
    exact Nat.add_le_add_right (W.eventAssignedRuns_card_le C) _
  have hOne : (1 : ℤ) ≤ (nativeGap : ℤ) := Int.ofNat_le.mpr hGap
  have hRead := all.event_history_geometry _ _ _ _ ordinary (fun v => projectedLatticeBox (original v) movie)
    (fun v hv p => (hAll v hv p).lower_gap hOne)
  have hLaneMask : (Finset.univ.biUnion fun p : ↥clipIndex => (rawClip p.val).finsetCells) = laneMask := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, laneMask]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.property, hp⟩, fun ⟨p, hp, hx⟩ => ⟨⟨p, hp⟩, hx⟩⟩
  rw [W.eventAssignedRuns_masks C, hLaneMask] at hRead
  exact ⟨atlas, own, all, hAll, hCard, hRead⟩

end ContinuousRectangleTilings.LiteralCohortTags
