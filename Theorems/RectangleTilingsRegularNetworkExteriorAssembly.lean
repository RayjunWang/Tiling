import Theorems.RectangleTilingsCoarseLeadNetworkChart
import Theorems.RectangleTilingsRegularRoomCornerClearance
import Theorems.RectangleTilingsRetainedGridWindows

/-! One actual coarse exterior around separated native rooms, lead tubes and regular shells. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior

private theorem coarseAtlas_specs {ι : Type} (B : HalfOpenLatticeBox 3)
    (I : Finset ι) (box : ι → HalfOpenLatticeBox 3) (phase : Site 3) (period fat : ℕ)
    (hFP : fat ≤ period) (hWidth : ∀ j, (fat : ℤ) ≤ B.upper j - B.lower j)
    (hBox : ∀ i ∈ I, ∀ j, IsCoarseAtlasCut B phase period fat j ((box i).lower j) ∧
      IsCoarseAtlasCut B phase period fat j ((box i).upper j)) :
    let L := endpointLevels I B box
    (∀ j, (L j).card ≤ 2 * I.card + 2) ∧
    (∀ j, B.lower j ∈ L j ∧ B.upper j ∈ L j) ∧
    (∀ i ∈ I, ∀ j, (box i).lower j ∈ L j ∧ (box i).upper j ∈ L j) ∧
    (∀ j x y, x ∈ L j → y ∈ L j → x < y → (fat : ℤ) ≤ y - x) := by
  intro L
  have hCut (j : Fin 3) (x : ℤ) (hx : x ∈ L j) : IsCoarseAtlasCut B phase period fat j x := by
    simp only [L, endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (hBox i hi j).1
    · exact (hBox i hi j).2
  refine ⟨endpointLevels_card I B box, fun j => by simp [L, endpointLevels], ?_, ?_⟩
  · intro i hi j
    simp only [L, endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))⟩
  · intro j x y hx hy hxy
    exact coarseAtlasCut_gap B phase period fat j hFP (hWidth j) x y (hCut j x hx) (hCut j y hy) hxy

/-- Build the common late chart from actual physical node and tube
geometry. The full raw native boxes stay removed. Each regular room is
restored outside its inner core and actual occupied face arms. -/
theorem exists_regularLeadNetworkExterior {κ V ε : Type} [Fintype κ] [Fintype V]
    (T : Finset ε) (B : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (room inner : V → HalfOpenLatticeBox 3) (arms : V → Finset AnnularRoomIndex)
    (outer core : ε → HalfOpenLatticeBox 3) (axis : ε → Fin 3) (g : ε → ℤ)
    (phase : Site 3) (period fat : ℕ) (hp : 0 < fat) (hFP : fat ≤ period)
    (hWidth : ∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) :
    let node : κ ⊕ V → HalfOpenLatticeBox 3 := Sum.elim raw room
    let I := (Finset.univ : Finset (κ ⊕ V))
    let all := (I.disjSum T).disjSum (Finset.univ : Finset V)
    let atlasBox : ((κ ⊕ V) ⊕ ε) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim node core) inner
    let levels := endpointLevels all B atlasBox
    let N := 2 * all.card + 2
    (∀ i ∈ all, ∀ j, IsCoarseAtlasCut B phase period fat j ((atlasBox i).lower j) ∧
      IsCoarseAtlasCut B phase period fat j ((atlasBox i).upper j)) →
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
  intro node I all atlasBox levels N hCoarse hNodes hPos hNonspan hPair hShell hg hOuter hOutNode
    hEnds hTube hRoom hArms hCenter background reserved occupied hNE
  have hFat := Int.natCast_pos.mpr hp
  obtain ⟨hCount, hAmbient, hCuts, hGaps⟩ := coarseAtlas_specs B all atlasBox phase period fat hFP hWidth hCoarse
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

end ContinuousRectangleTilings
