import Theorems.RectangleTilingsRegularNetworkExteriorAssembly
import Theorems.RectangleTilingsMixedNativeProjectedClosure

/-! Build and positively fill the actual mixed regular exterior atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

/-- The common exterior is constructed from physical endpoint data.
Receivers can be actual adjacent background cells or retained room
annulus cells. Their native packets are absorbed on those very cells. -/
theorem TwoAxisCondition.exists_positiveRegularMixedProjectedExterior_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap : ℕ, clearance ≤ gap →
      ∀ {κ σ V ε : Type} [Fintype κ] [Fintype σ] [Fintype V]
        (tubes : Finset ε) (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3) (room inner : V → HalfOpenLatticeBox 3)
        (arms : V → Finset AnnularRoomIndex) (outer tubeCore : ε → HalfOpenLatticeBox 3)
        (axis : ε → Fin 3) (g : ε → ℤ) (phase : Site 3) (period : ℕ)
        (core : κ → Finset (Site 3)) (X : ∀ p, ExteriorReceiver Q M a K gap (R p))
        (receiver : κ → HalfOpenLatticeBox 3),
      let raw : κ ⊕ σ → HalfOpenLatticeBox 3 := Sum.elim R stationary
      let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim raw room
      let I := (Finset.univ : Finset ((κ ⊕ σ) ⊕ V))
      let all := (I.disjSum tubes).disjSum (Finset.univ : Finset V)
      let atlasBox : (((κ ⊕ σ) ⊕ V) ⊕ ε) ⊕ V → HalfOpenLatticeBox 3 :=
        Sum.elim (Sum.elim node tubeCore) inner
      let levels := ProjectedRodExterior.endpointLevels all B atlasBox
      let n := 2 * all.card + 2
      let background := B.finsetCells \ (I.biUnion (fun i => (node i).finsetCells) ∪
        tubes.biUnion fun e => (tubeCore e).finsetCells)
      let occupied (v : V) := (inner v).finsetCells ∪
        (arms v).biUnion fun t => (annularGridCell (room v) (inner v) t).finsetCells
      let reserved := ((Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        tubes.biUnion fun e => (tubeCore e).finsetCells) ∪ Finset.univ.biUnion occupied
      fat ≤ period → (∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ i ∈ all, ∀ j, IsCoarseAtlasCut B phase period fat j ((atlasBox i).lower j) ∧
        IsCoarseAtlasCut B phase period fat j ((atlasBox i).upper j)) →
      (∀ i, (node i).IsNestedIn B) → (∀ i j, (node i).lower j < (node i).upper j) →
      (∀ i, ProjectedRodExterior.NonspanningTwo B (node i)) →
      (Pairwise fun i k => (node i).SeparatedBy (node k) 1) →
      (∀ e ∈ tubes, StraightCorridorShell (outer e) (tubeCore e) (axis e) (g e)) →
      (∀ e ∈ tubes, 0 < g e) →
      (∀ e ∈ tubes, (outer e).IsNestedIn B) →
      (∀ e ∈ tubes, ∀ i, Disjoint (outer e).cells (node i).cells) →
      (∀ e ∈ tubes, TubeEndAttachment I B node (outer e) (tubeCore e) (axis e)) →
      (∀ e ∈ tubes, ∀ f ∈ tubes, e ≠ f → Disjoint (outer e).cells (tubeCore f).cells) →
      (∀ v, AnnularRoomMargins (room v) (inner v) (fat : ℤ)) →
      (∀ v, arms v ⊆ annularRoomArms) →
      (∀ v e, e ∈ tubes → ∀ x ∈ (room v).cells,
        x ∈ StraightCorridorShell.endSites (outer e) (tubeCore e) (axis e) →
        ∀ j ≠ axis e, (inner v).lower j ≤ x j ∧ x j < (inner v).upper j) →
      background.Nonempty → (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, (receiver p).IsGridCell levels ∧ (receiver p).lower ∈ background ∨
        ∃ (v : V) (t : AnnularRetainedRoom (room v) (inner v) (arms v)), receiver p = t.cell) →
      (∀ p, (R p).finsetCells ⊆ B.finsetCells \ reserved) →
      (∀ p, core p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (∀ p, FiniteRegionTiling Q (((R p).finsetCells \ core p) ∪ (X p).output)) →
      (∀ p, (receiver p).lower (X p).axis ≤ (X p).receivingBox.lower (X p).axis ∧
        (X p).receivingBox.upper (X p).axis ≤ (receiver p).upper (X p).axis) →
      (∀ p j, j ≠ (X p).axis → (receiver p).lower j ≤ (X p).frame.frame.box.lower j ∧
        (X p).frame.frame.box.upper j ≤ (receiver p).upper j) →
      (∀ p j, j ≠ (X p).axis → (R p).lower j ≤ (receiver p).lower j ∧ (receiver p).upper j ≤ (R p).upper j) →
      (∀ p, if (X p).reflected then (receiver p).upper (X p).axis = (R p).lower (X p).axis
        else (receiver p).lower (X p).axis = (R p).upper (X p).axis) →
      finiteRegionCharge Q (B.finsetCells \ (reserved ∪ Finset.univ.biUnion core)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (reserved ∪ Finset.univ.biUnion core)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveMixedNativeProjectedClosure_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap κ σ V ε _ _ _ tubes B R stationary room inner arms outer tubeCore axis g phase period core X receiver
    raw node I all atlasBox levels n background occupied reserved hFP hWide hCuts hNodes hPos hNonspan hApart
    hShell hPosG hOut hAvoid hEnds hTube hRoom hArms hCenter hBackground hN hCount hMark
    hRaw hCore hRGap hLocal hNormal hTangent hCover hFace hZero
  let coreTubes := tubes.biUnion fun e => (tubeCore e).finsetCells
  let roomPieces := Finset.univ.biUnion occupied
  let rawAll := Finset.univ.biUnion fun p => (raw p).finsetCells
  let running := Finset.univ.biUnion fun p => (R p).finsetCells
  have hSplit : rawAll = running ∪ (Finset.univ.biUnion fun p => (stationary p).finsetCells) := by
    ext x
    simp only [rawAll, raw, running, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨p | p, hp⟩
      · exact Or.inl ⟨p, hp⟩
      · exact Or.inr ⟨p, hp⟩
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact ⟨Sum.inl p, hp⟩
      · exact ⟨Sum.inr p, hp⟩
  have chosen : ∃ C : ExteriorFatChart fat (B.finsetCells \ ((rawAll ∪ coreTubes) ∪ roomPieces)),
      C.count ≤ N ∧ ∀ p, ∃ v : Fin C.count, C.cell v = receiver p := by
    obtain ⟨C, hC, hGrid, hAnnulus⟩ := exists_regularLeadNetworkExterior tubes B raw room inner arms
      outer tubeCore axis g phase period fat hFat hFP hWide hCuts hNodes hPos hNonspan hApart hShell hPosG
      hOut hAvoid hEnds hTube hRoom hArms hCenter hBackground
    refine ⟨C, hC.trans hN, fun p => ?_⟩
    rcases hMark p with ⟨hg, hl⟩ | ⟨v, t, ht⟩
    · exact hGrid (receiver p) hg hl
    · rw [ht]
      exact hAnnulus v t
  have hExact : (rawAll ∪ coreTubes) ∪ roomPieces = reserved ∪ running := by
    rw [hSplit]
    change (running ∪ (Finset.univ.biUnion fun p => (stationary p).finsetCells)) ∪ coreTubes ∪ roomPieces =
      (((Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪ coreTubes) ∪ roomPieces) ∪ running
    ac_rfl
  rw [hExact] at chosen
  obtain ⟨C, hC, hChosen⟩ := chosen
  choose mark hMark using hChosen
  have hRPos (p : κ) (j : Fin 3) : (R p).lower j < (R p).upper j := hPos (.inl (.inl p)) j
  apply fill gap hGap B.finsetCells reserved R core X C mark hRaw hCore hRGap hLocal hC hCount hRPos
  · intro p
    rw [hMark p]
    exact hNormal p
  · intro p
    simpa only [hMark p] using hTangent p
  · intro p
    simpa only [hMark p] using hCover p
  · intro p
    rw [hMark p]
    exact hFace p
  · exact hZero

end ContinuousRectangleTilings
