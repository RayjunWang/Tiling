import Theorems.RectangleTilingsRegularMixedProjectedExterior
import Theorems.RectangleTilingsHeterogeneousReceiverSites

/-! Choose the actual native and stationary receivers and fill the common exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings

/-- The exact projected shell is filled using local outlets and the actual
common coarse atlas. The receiver cells and packets are chosen in the proof. -/
theorem TwoAxisCondition.exists_positiveRegularProjectedExterior_from_sites_with_fat_floor_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height chartFat : ℕ, clearance ≤ gap → fat ≤ chartFat →
      ∀ {κ σ V ε : Type} [Fintype κ] [Fintype σ] [Fintype V]
        (tubes : Finset ε) (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3) (room inner : V → HalfOpenLatticeBox 3)
        (arms : V → Finset AnnularRoomIndex) (outer tubeCore : ε → HalfOpenLatticeBox 3)
        (axis : ε → Fin 3) (g : ε → ℤ) (phase : Site 3) (period : ℕ)
        (core : κ → Finset (Site 3))
        (S : ∀ p, ProjectedReceiverSite Q M a K gap height (R p) (core p)),
      let raw : κ ⊕ σ → HalfOpenLatticeBox 3 := Sum.elim R stationary
      let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim raw room
      let I := (Finset.univ : Finset ((κ ⊕ σ) ⊕ V))
      let all := (I.disjSum tubes).disjSum (Finset.univ : Finset V)
      let atlasBox : (((κ ⊕ σ) ⊕ V) ⊕ ε) ⊕ V → HalfOpenLatticeBox 3 :=
        Sum.elim (Sum.elim node tubeCore) inner
      let n := 2 * all.card + 2
      let background := B.finsetCells \ (I.biUnion (fun i => (node i).finsetCells) ∪
        tubes.biUnion fun e => (tubeCore e).finsetCells)
      let occupied (v : V) := (inner v).finsetCells ∪
        (arms v).biUnion fun t => (annularGridCell (room v) (inner v) t).finsetCells
      let reserved := ((Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        tubes.biUnion fun e => (tubeCore e).finsetCells) ∪ Finset.univ.biUnion occupied
      chartFat ≤ period → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ i ∈ all, ∀ j, IsCoarseAtlasCut B phase period chartFat j ((atlasBox i).lower j) ∧
        IsCoarseAtlasCut B phase period chartFat j ((atlasBox i).upper j)) →
      (∀ i, (node i).IsNestedIn B) → (∀ i j, (node i).lower j < (node i).upper j) →
      (∀ i, ProjectedRodExterior.NonspanningTwo B (node i)) →
      (Pairwise fun i k => (node i).SeparatedBy (node k) 1) →
      (∀ e ∈ tubes, StraightCorridorShell (outer e) (tubeCore e) (axis e) (g e)) →
      (∀ e ∈ tubes, 0 < g e) →
      (∀ e ∈ tubes, (outer e).IsNestedIn B) →
      (∀ e ∈ tubes, ∀ i, Disjoint (outer e).cells (node i).cells) →
      (∀ e ∈ tubes, TubeEndAttachment I B node (outer e) (tubeCore e) (axis e)) →
      (∀ e ∈ tubes, ∀ f ∈ tubes, e ≠ f → Disjoint (outer e).cells (tubeCore f).cells) →
      (∀ v, AnnularRoomMargins (room v) (inner v) (chartFat : ℤ)) →
      (∀ v, arms v ⊆ annularRoomArms) →
      (∀ v e, e ∈ tubes → ∀ x ∈ (room v).cells,
        x ∈ StraightCorridorShell.endSites (outer e) (tubeCore e) (axis e) →
        ∀ j ≠ axis e, (inner v).lower j ≤ x j ∧ x j < (inner v).upper j) →
      background.Nonempty → (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, (R p).finsetCells ⊆ B.finsetCells \ reserved) →
      (∀ p, core p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (height : ℤ) ≤ chartFat → (∀ p, (S p).required < chartFat) →
      (∀ p, if (S p).side then B.lower (S p).axis < (R p).lower (S p).axis
        else (R p).upper (S p).axis < B.upper (S p).axis) →
      (∀ p e, e ∈ tubes → enclosureFaceInnerCornerSite (R p) (S p).axis (S p).side ∉
        StraightCorridorShell.endSites (outer e) (tubeCore e) (axis e)) →
      finiteRegionCharge Q (B.finsetCells \ (reserved ∪ Finset.univ.biUnion core)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (reserved ∪ Finset.univ.biUnion core)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveRegularMixedProjectedExterior_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro gap height chartFat hGap hFatLe κ σ V ε _ _ _ tubes B R stationary room inner arms outer tubeCore axis g phase period core S
    raw node I all atlasBox n background occupied reserved hFP hWide hCuts hNodes hPos hNonspan hApart
    hShell hPosG hOut hAvoid hEnds hTube hRoom hArms hCenter hBackground hN hCount hRaw hCore hRGap
    hDepth hRequired hFar hMouth hZero
  let levels := ProjectedRodExterior.endpointLevels all B atlasBox
  have hLevels (j : Fin 3) (z : ℤ) (hz : z ∈ levels j) : IsCoarseAtlasCut B phase period chartFat j z := by
    change z ∈ ProjectedRodExterior.endpointLevels all B atlasBox j at hz
    simp only [ProjectedRodExterior.endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (hCuts t ht j).1
    · exact (hCuts t ht j).2
  have hGapLevels (j : Fin 3) (x y : ℤ) (hx : x ∈ levels j) (hy : y ∈ levels j) (hxy : x < y) :
      (chartFat : ℤ) ≤ y - x :=
    coarseAtlasCut_gap B phase period chartFat j hFP (hWide j) x y (hLevels j x hx) (hLevels j y hy) hxy
  have hLevelSub (t : (((κ ⊕ σ) ⊕ V) ⊕ ε) ⊕ V) (ht : t ∈ all) (j : Fin 3) :
      (atlasBox t).lower j ∈ levels j ∧ (atlasBox t).upper j ∈ levels j := by
    simp only [levels, ProjectedRodExterior.endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩))⟩
  have hBoxLevels (t : (κ ⊕ σ) ⊕ V) (_ht : t ∈ I) (j : Fin 3) :
      (node t).lower j ∈ levels j ∧ (node t).upper j ∈ levels j :=
    hLevelSub (.inl (.inl t)) (by simp [all, I]) j
  have hTubeLevels (t : ε) (ht : t ∈ tubes) (j : Fin 3) :
      (tubeCore t).lower j ∈ levels j ∧ (tubeCore t).upper j ∈ levels j :=
    hLevelSub (.inl (.inr t)) (by simp [all, ht]) j
  obtain ⟨receiver, X, hMark, hLocal, hNormal, hTang, hCover, hFace⟩ :=
    exists_projectedReceiverPackets_from_sites I tubes B node outer tubeCore axis g levels chartFat
      (fun p => Sum.inl (Sum.inl p)) core S (by simp [I])
      (by simp [levels, ProjectedRodExterior.endpointLevels])
      hBoxLevels hTubeLevels hGapLevels (fun t _ => hNodes t) (fun t _ => hPos t)
      (fun _ _ _ _ h => hApart h) hShell hPosG (fun e he p _ => hAvoid e he p)
      hDepth hRequired hFar hMouth

  have hLess : (fat : ℤ) ≤ (chartFat : ℤ) := Int.ofNat_le.mpr hFatLe
  have hAtlasWeak : ∀ i ∈ all, ∀ j, IsCoarseAtlasCut B phase period fat j ((atlasBox i).lower j) ∧
      IsCoarseAtlasCut B phase period fat j ((atlasBox i).upper j) := by
    intro i hi j
    have hWeak (x : ℤ) (hx : IsCoarseAtlasCut B phase period chartFat j x) :
        IsCoarseAtlasCut B phase period fat j x := by
      rcases hx with h | h | ⟨hp, hl, hu⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hp, by omega, by omega⟩)
    exact ⟨hWeak _ (hCuts i hi j).1, hWeak _ (hCuts i hi j).2⟩
  exact fill gap hGap tubes B R stationary room inner arms outer tubeCore axis g phase period core X receiver
    (hFatLe.trans hFP) (fun j => hLess.trans (hWide j)) hAtlasWeak hNodes hPos hNonspan hApart
    hShell hPosG hOut hAvoid hEnds hTube (fun v j c => hLess.trans (hRoom v j c)) hArms hCenter
    hBackground hN hCount (fun p => Or.inl (hMark p)) hRaw hCore hRGap hLocal hNormal hTang hCover hFace hZero

end ContinuousRectangleTilings
