import Theorems.RectangleTilingsProjectedExteriorFatFloor
import Theorems.RectangleTilingsAtlasEndpointGaps

/-! Positive projected exteriors for any separated finite set of literal cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior

/-- Build the common late chart from actual physical node and tube
geometry. The full raw native boxes stay removed. Each regular room is
restored outside its inner core and actual occupied face arms. -/
theorem exists_regularLeadNetworkExterior_of_endpoint_gaps {κ V ε : Type} [Fintype κ] [Fintype V]
    (T : Finset ε) (B : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (room inner : V → HalfOpenLatticeBox 3) (arms : V → Finset AnnularRoomIndex)
    (outer core : ε → HalfOpenLatticeBox 3) (axis : ε → Fin 3) (g : ε → ℤ)
    (fat : ℕ) (hp : 0 < fat) :
    let node : κ ⊕ V → HalfOpenLatticeBox 3 := Sum.elim raw room
    let I := (Finset.univ : Finset (κ ⊕ V))
    let all := (I.disjSum T).disjSum (Finset.univ : Finset V)
    let atlasBox : ((κ ⊕ V) ⊕ ε) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim node core) inner
    let levels := endpointLevels all B atlasBox
    let N := 2 * all.card + 2
    EndpointGaps all B atlasBox fat →
    (∀ i, (node i).IsNestedIn B) → (∀ i j, (node i).lower j < (node i).upper j) →
    (∀ i, NonspanningTwo B (node i)) →
    (Pairwise fun i k => (node i).SeparatedBy (node k) 1) →
    (∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e)) →
    (∀ e ∈ T, 0 < g e) →
    (∀ e ∈ T, (outer e).IsNestedIn B) →
    (∀ e ∈ T, ∀ i, Disjoint (outer e).cells (node i).cells) →
    (∀ e ∈ T, TubeEndAttachment I B node (outer e) (core e) (axis e)) →
    (∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (outer e).cells (core f).cells) →
    (∀ v, AnnularRoomMargins (room v) (inner v) (fat : ℤ)) →
    (∀ v, arms v ⊆ annularRoomArms) →
    (∀ v e, e ∈ T → ∀ x ∈ (room v).cells,
      x ∈ StraightCorridorShell.endSites (outer e) (core e) (axis e) →
      ∀ j ≠ axis e, (inner v).lower j ≤ x j ∧ x j < (inner v).upper j) →
    let background := B.finsetCells \ (I.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)
    let reserved := (Finset.univ.biUnion fun i => (raw i).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells
    let occupied (v : V) := (inner v).finsetCells ∪
      (arms v).biUnion fun a => (annularGridCell (room v) (inner v) a).finsetCells
    background.Nonempty →
    ∃ A : ExteriorFatChart fat (B.finsetCells \ (reserved ∪ Finset.univ.biUnion occupied)),
      A.count ≤ (N * N) ^ 3 + 26 * Fintype.card V ∧
      (∀ x : HalfOpenLatticeBox 3, x.IsGridCell levels → x.lower ∈ background → ∃ v, A.cell v = x) ∧
      ∀ v (c : AnnularRetainedRoom (room v) (inner v) (arms v)), ∃ w, A.cell w = c.cell := by
  classical
  intro node I all atlasBox levels N hGaps hNodes hPos hNonspan hPair hShell hg hOuter hOutNode
    hEnds hTube hRoom hArms hCenter background reserved occupied hNE
  have hFat := Int.natCast_pos.mpr hp
  have hCount : ∀ j, (levels j).card ≤ N := endpointLevels_card all B atlasBox
  have hAmbient (j : Fin 3) : B.lower j ∈ levels j ∧ B.upper j ∈ levels j := by
    simp [levels, endpointLevels]
  have hCuts (q : ((κ ⊕ V) ⊕ ε) ⊕ V) (hq : q ∈ all) (j : Fin 3) :
      (atlasBox q).lower j ∈ levels j ∧ (atlasBox q).upper j ∈ levels j := by
    simp only [levels, endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩))⟩
  have hn (i : κ ⊕ V) (j : Fin 3) : (node i).lower j ∈ levels j ∧ (node i).upper j ∈ levels j :=
    hCuts (.inl (.inl i)) (Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))) j
  have ht (e : ε) (he : e ∈ T) (j : Fin 3) : (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j :=
    hCuts (.inl (.inr e)) (Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr he)) j
  have hi (v : V) (j : Fin 3) : (inner v).lower j ∈ levels j ∧ (inner v).upper j ∈ levels j :=
    hCuts (.inr v) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)) j
  obtain ⟨A₀, hA₀, hGrid⟩ := exists_attachedTubeNetwork_fatChart I T B node outer core axis g
    (fun i _ => hNodes i) (fun i _ => hPos i) (fun i _ => hNonspan i)
    (fun _ _ _ _ h => hPair h) hShell hg hOuter (fun e he i _ => hOutNode e he i) hEnds hTube
    levels N fat hCount hAmbient (fun i _ => hn i) ht hGaps hNE
  have hInside (v : V) : (room v).finsetCells ⊆ B.finsetCells \ reserved := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hNodes (.inr v)).finsetCells_subset hx, ?_⟩
    intro hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨i, _, hi'⟩ := Finset.mem_biUnion.mp hc
      exact Finset.disjoint_left.mp ((hPair (Sum.inr_ne_inl : (Sum.inr v : κ ⊕ V) ≠ Sum.inl i)).disjoint_finsetCells
        (by norm_num)) hx hi'
    · obtain ⟨e, he, ht'⟩ := Finset.mem_biUnion.mp hc
      have hIn := ((hShell e he).nested (hg e he).le).finsetCells_subset ht'
      exact Set.disjoint_left.mp (hOutNode e he (.inr v)) (((outer e).mem_finsetCells_iff x).mp hIn)
        (((room v).mem_finsetCells_iff x).mp hx)
  have hRooms : Pairwise fun v w => Disjoint (room v).finsetCells (room w).finsetCells :=
    fun v w hne => (hPair (fun h => hne (Sum.inr.inj h))).disjoint_finsetCells (by norm_num)
  let bulk := B.finsetCells \ (reserved ∪ Finset.univ.biUnion fun v => (room v).finsetCells)
  have hEq : bulk = background := by
    ext x
    simp only [bulk, background, reserved, I, node, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hB, hNo⟩
      refine ⟨hB, ?_⟩
      rintro (⟨(i | v), hx⟩ | ⟨e, he, hx⟩)
      · exact hNo (Or.inl (Or.inl ⟨i, hx⟩))
      · exact hNo (Or.inr ⟨v, hx⟩)
      · exact hNo (Or.inl (Or.inr ⟨e, he, hx⟩))
    · rintro ⟨hB, hNo⟩
      refine ⟨hB, ?_⟩
      rintro ((⟨i, hx⟩ | ⟨e, he, hx⟩) | ⟨v, hx⟩)
      · exact hNo (Or.inl ⟨.inl i, hx⟩)
      · exact hNo (Or.inr ⟨e, he, hx⟩)
      · exact hNo (Or.inl ⟨.inr v, hx⟩)
  have transport : ∀ {U W : Finset (Site 3)}, U = W →
      ∀ A : ExteriorFatChart fat U, (∀ v, (A.cell v).IsGridCell levels) →
      ∃ C : ExteriorFatChart fat W, C.count = A.count ∧
        (∀ v, (C.cell v).IsGridCell levels) ∧
        ∀ v, ∃ u, C.cell u = A.cell v := by
    intro U W he C hC
    subst W
    exact ⟨C, rfl, hC, fun v => ⟨v, rfl⟩⟩
  obtain ⟨A, hCA, hCG, hKeep⟩ := transport hEq.symm A₀ hGrid
  have hTouch (v : V) : ∃ c : AnnularRetainedRoom (room v) (inner v) (arms v),
      ∃ x ∈ c.cell.cells, ∃ y ∈ bulk, WireGridAdjacent y x := by
    rw [hEq]
    exact exists_regularRoomCorner_neighbor I T B node outer core axis g (.inr v) (Finset.mem_univ _) (inner v)
      fat hFat (hRoom v) (arms v) (hArms v) (hNodes (.inr v)) (hNonspan (.inr v))
      (fun _ _ _ _ h => hPair h) hShell hg (fun e he => hOutNode e he (.inr v)) (hCenter v)
  obtain ⟨A', hA', hCarry, hShells⟩ :=
    exists_attachRegularRoomShells B.finsetCells reserved room inner arms fat hFat hRoom hArms
      hInside hRooms levels (fun v j => ⟨hn (.inr v) j, hi v j⟩) hGaps A hCG hTouch
  refine ⟨A', hA'.trans (Nat.add_le_add_right (hCA ▸ hA₀) _), ?_, hShells⟩
  intro x hx hx'
  obtain ⟨v, hv⟩ := A₀.retains_gridCell levels hGrid x hx hx'
  obtain ⟨u, hu⟩ := hKeep v
  obtain ⟨w, hw⟩ := hCarry u
  exact ⟨w, hw.trans (hu.trans hv)⟩

/-- The common exterior is constructed from physical endpoint data.
Receivers can be actual adjacent background cells or retained room
annulus cells. Their native packets are absorbed on those very cells. -/
theorem TwoAxisCondition.exists_positiveRegularMixedProjectedExterior_of_endpoint_gaps_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap : ℕ, clearance ≤ gap →
      ∀ {κ σ V ε : Type} [Fintype κ] [Fintype σ] [Fintype V]
        (tubes : Finset ε) (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3) (room inner : V → HalfOpenLatticeBox 3)
        (arms : V → Finset AnnularRoomIndex) (outer tubeCore : ε → HalfOpenLatticeBox 3)
        (axis : ε → Fin 3) (g : ε → ℤ)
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
      EndpointGaps all B atlasBox fat →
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
  intro gap hGap κ σ V ε _ _ _ tubes B R stationary room inner arms outer tubeCore axis g core X receiver
    raw node I all atlasBox levels n background occupied reserved hGaps hNodes hPos hNonspan hApart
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
    obtain ⟨C, hC, hGrid, hAnnulus⟩ := exists_regularLeadNetworkExterior_of_endpoint_gaps tubes B raw room inner arms
      outer tubeCore axis g fat hFat hGaps hNodes hPos hNonspan hApart hShell hPosG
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

/-- The exact projected shell is filled using local outlets and the actual
common coarse atlas. The receiver cells and packets are chosen in the proof. -/
theorem TwoAxisCondition.exists_positiveRegularProjectedExterior_from_sites_of_endpoint_gaps_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height chartFat : ℕ, clearance ≤ gap → fat ≤ chartFat →
      ∀ {κ σ V ε : Type} [Fintype κ] [Fintype σ] [Fintype V]
        (tubes : Finset ε) (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3) (room inner : V → HalfOpenLatticeBox 3)
        (arms : V → Finset AnnularRoomIndex) (outer tubeCore : ε → HalfOpenLatticeBox 3)
        (axis : ε → Fin 3) (g : ε → ℤ)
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
      EndpointGaps all B atlasBox chartFat →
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
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveRegularMixedProjectedExterior_of_endpoint_gaps_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro gap height chartFat hGap hFatLe κ σ V ε _ _ _ tubes B R stationary room inner arms outer tubeCore axis g core S
    raw node I all atlasBox n background occupied reserved hGapLevels hNodes hPos hNonspan hApart
    hShell hPosG hOut hAvoid hEnds hTube hRoom hArms hCenter hBackground hN hCount hRaw hCore hRGap
    hDepth hRequired hFar hMouth hZero
  let levels := ProjectedRodExterior.endpointLevels all B atlasBox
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
  exact fill gap hGap tubes B R stationary room inner arms outer tubeCore axis g core X receiver
    (hGapLevels.weaken hFatLe) hNodes hPos hNonspan hApart
    hShell hPosG hOut hAvoid hEnds hTube (fun v j c => hLess.trans (hRoom v j c)) hArms hCenter
    hBackground hN hCount (fun p => Or.inl (hMark p)) hRaw hCore hRGap hLocal hNormal hTang hCover hFace hZero

end ContinuousRectangleTilings
