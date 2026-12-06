import Theorems.RectangleTilingsGuardedProjectedEventExterior
import Theorems.RectangleTilingsGappedRegularProjectedExterior
import Theorems.RectangleTilingsCommonAtlasCuts

/-! The complete projected event complement uses the actual common endpoint atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem exists_boundary_site_outside_stationary {σ : Type} [Fintype σ]
    (B : HalfOpenLatticeBox 3) (stationary : σ → HalfOpenLatticeBox 3)
    (hB : ∀ j, B.lower j < B.upper j) (hNest : ∀ p, (stationary p).IsNestedIn B)
    (hPos : ∀ p j, (stationary p).lower j < (stationary p).upper j)
    (hNonspan : ∀ p, ProjectedRodExterior.NonspanningTwo B (stationary p))
    (hPair : Pairwise fun p q => (stationary p).SeparatedBy (stationary q) 1) :
    ∃ x ∈ B.finsetCells, (∃ j, x j = B.lower j) ∧ ∀ p, x ∉ (stationary p).finsetCells := by
  classical
  by_cases h : B.lower ∈ Finset.univ.biUnion (fun p => (stationary p).finsetCells)
  · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
    let R := stationary p
    have hAt (j : Fin 3) : R.lower j = B.lower j :=
      le_antisymm (((R.mem_finsetCells_iff _).mp hp) j).1 (hNest p j).1
    obtain ⟨j, k, hne, hGap, _⟩ := hNonspan p
    have hFace : R.upper j < B.upper j := hGap.resolve_left (by rw [hAt j]; exact lt_irrefl _)
    let x := enclosureFaceNeighborSite R j false
    have hx := enclosureFaceNeighborSite_mem_exterior B Finset.univ stationary p (Finset.mem_univ p)
      R rfl j false (hNest p) (hPos p) hFace (fun q _ hn => hPair hn.symm)
    obtain ⟨hxB, hxAvoid⟩ := Finset.mem_sdiff.mp hx
    refine ⟨x, hxB, ⟨k, ?_⟩, fun q hq => hxAvoid (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hq⟩)⟩
    simpa only [x, enclosureFaceNeighborSite, Function.update_of_ne hne.symm] using hAt k
  · exact ⟨B.lower, (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩), ⟨0, rfl⟩,
      fun q hq => h (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hq⟩)⟩

/-- Fill the precise projected complement of actual native nodes,
stationary reserves and the entire regular layout. The proof discovers
the atlas, its corner receiver cells and their positive packet tilings.
The core-width and quantifier order allow a late common mesh. -/
theorem TwoAxisCondition.exists_positiveActualNativeProjectedExterior_of_endpoint_gaps_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height chartFat : ℕ, clearance ≤ gap → fat ≤ chartFat →
      ∀ {V E J κ σ : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype κ] [Fintype σ]
        (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3) (stationary : σ → HalfOpenLatticeBox 3)
        (mesh : ℕ) (_hMesh : 0 < mesh) (L : ProtectedNetworkLayout V E (mesh : ℤ))
        (owner : J → κ) (q : J → Site 3) (side : J → Bool) (remote : J → V)
        (omitted : κ → Finset (Site 3))
        (S : ∀ p, ProjectedReceiverSite Q M a K gap height (R p) (omitted p)),
      let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim R stationary) L.room
      let outer (e : E ⊕ J) := e.elim L.corridor
        (fun t => nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false)
      let core (e : E ⊕ J) := e.elim L.corridorCore
        (fun t => nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true)
      let atlasBox : ((((κ ⊕ σ) ⊕ V) ⊕ (E ⊕ J)) ⊕ V) → HalfOpenLatticeBox 3 :=
        Sum.elim (Sum.elim node core) L.roomCore
      let atlasKeys := ((Finset.univ : Finset ((κ ⊕ σ) ⊕ V)).disjSum
        (Finset.univ : Finset (E ⊕ J))).disjSum (Finset.univ : Finset V)
      let n := 2 * (Fintype.card κ + Fintype.card σ + Fintype.card V + (Fintype.card E + Fintype.card J) +
        Fintype.card V) + 2
      let late := L.innerNetwork ∪ Finset.univ.biUnion fun t =>
        (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true).finsetCells
      let saved := (Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪ late
      let background := B.finsetCells \ (Finset.univ.biUnion (fun i => (node i).finsetCells) ∪
        Finset.univ.biUnion (fun e => (core e).finsetCells))
      chartFat ≤ mesh → ProjectedRodExterior.EndpointGaps atlasKeys B atlasBox chartFat →
      (∀ p, (node p).IsNestedIn B) → (∀ p j, (node p).lower j < (node p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (node p)) →
      (Pairwise fun p r => (node p).SeparatedBy (node r) 1) →
      (∀ t, (S (owner t)).axis = 2 ∧ (S (owner t)).side = side t) →
      (∀ t, L.room (remote t) = placedGridRoom mesh (q t) ∧ L.roomCore (remote t) = placedGridCore mesh (q t)) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (owner t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (owner t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).2 -
        (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).1) →
      (∀ e, (outer e).IsNestedIn B) →
      (∀ e p, Disjoint (outer e).cells (node p).cells) →
      (Pairwise fun e d => Disjoint (outer e).finsetCells (outer d).finsetCells) →
      (Nonempty κ ∨ background.Nonempty) →
      (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, (R p).finsetCells ⊆ B.finsetCells \ saved) →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (height : ℤ) ≤ chartFat → (∀ p, (S p).required < chartFat) →
      (∀ p, if (S p).side then B.lower (S p).axis < (R p).lower (S p).axis
        else (R p).upper (S p).axis < B.upper (S p).axis) →
      finiteRegionCharge Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveRegularProjectedExterior_from_sites_of_endpoint_gaps_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap height chartFat hGap hFloor V E J κ σ _ _ _ _ _ B R stationary mesh hMesh L owner q side remote omitted S
    node outer core atlasBox atlasKeys n late saved background hMeshFat hCut hNest hPos hNonspan hApart hOwn hRoom hFit
    hLength hOuter hOuterAway hTubeApart hLive hN hCount hR hOmit hRG hDepth hRequired hFar hZero
  let axis (e : E ⊕ J) : Fin 3 := e.elim L.axis (fun _ => 2)
  have hMg := Int.natCast_pos.mpr hMesh
  have hShell (e : E ⊕ J) : StraightCorridorShell (outer e) (core e) (axis e) (mesh : ℤ) := by
    cases e with
    | inl e => exact L.corridorShell e
    | inr t => exact nativeWideLead_shell (R (owner t)) mesh (q t) (side t) (hLength t)
  obtain ⟨hEnd, hCenter, hMouth⟩ :=
    L.nativeLead_commonContacts B R stationary mesh hMesh owner q side remote
      (fun p => (S p).axis) (fun p => (S p).side) hOwn hRoom (fun p => hPos (.inl (.inl p))) hFit hApart
  have hBackground : background.Nonempty := by
    rcases hLive with hn | hp
    · obtain ⟨p⟩ := hn
      let x := enclosureFaceNeighborSite (R p) (S p).axis (S p).side
      have hx : x ∈ cohortCommonExterior B Finset.univ node :=
        enclosureFaceNeighborSite_mem_exterior B Finset.univ node (.inl (.inl p))
          (Finset.mem_univ _) (R p) rfl (S p).axis (S p).side (hNest (.inl (.inl p))) (hPos (.inl (.inl p))) (hFar p)
          (fun t _ h => hApart h.symm)
      obtain ⟨hXB, hAway⟩ := Finset.mem_sdiff.mp hx
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hXB, ?_⟩⟩
      intro h
      rcases Finset.mem_union.mp h with hn | he
      · exact hAway hn
      · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp he
        exact (hShell e).cornerNeighbor_avoids_core hMg (S p).axis (S p).side
          (hPos (.inl (.inl p))) (hOuterAway e (.inl (.inl p))) (hMouth p e)
          (((core e).mem_finsetCells_iff _).mp he)
    · exact hp
  let occupied (v : V) := (L.roomCore v).finsetCells ∪
    (L.arms v).biUnion fun t => (annularGridCell (L.room v) (L.roomCore v) t).finsetCells
  have hTube :
      (Finset.univ.biUnion fun e : E ⊕ J => (core e).finsetCells) =
        (Finset.univ.biUnion fun e : E => (L.corridorCore e).finsetCells) ∪
          Finset.univ.biUnion (fun t : J => (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true).finsetCells) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨e | t, h⟩
      · exact Or.inl ⟨e, h⟩
      · exact Or.inr ⟨t, h⟩
    · rintro (⟨e, h⟩ | ⟨t, h⟩)
      · exact ⟨.inl e, h⟩
      · exact ⟨.inr t, h⟩
  have hSaved :
      (((Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        Finset.univ.biUnion (fun e : E ⊕ J => (core e).finsetCells)) ∪
        Finset.univ.biUnion occupied) = saved := by
    rw [hTube]
    unfold saved late
    rw [L.innerNetwork_eq_rooms_union_links]
    change _ = _ ∪ ((Finset.univ.biUnion occupied ∪ _) ∪ _)
    ac_rfl
  rw [← hSaved] at hR hZero ⊢
  apply fill gap height chartFat hGap hFloor Finset.univ B R stationary L.room L.roomCore L.arms
    outer core axis (fun _ => (mesh : ℤ)) omitted S
  · exact hCut
  · exact hNest
  · exact hPos
  · exact hNonspan
  · exact hApart
  · exact fun e _ => hShell e
  · exact fun _ _ => hMg
  · exact fun e _ => hOuter e
  · exact fun e _ p => hOuterAway e p
  · exact fun e _ => hEnd e
  · intro e _ d _ hne
    have hD := hTubeApart hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply Finset.disjoint_left.mp hD (((outer e).mem_finsetCells_iff _).mpr hx)
    exact ((outer d).mem_finsetCells_iff _).mpr fun j =>
      ⟨((hShell d).nested hMg.le j).1.trans (hy j).1, (hy j).2.trans_le ((hShell d).nested hMg.le j).2.2⟩
  · exact fun v j c => (Int.ofNat_le.mpr hMeshFat).trans (L.roomMargins v j c)
  · exact L.arms_valid
  · exact fun v e _ x hx he j hj => hCenter v e x hx he j hj
  · exact hBackground
  · simpa only [Finset.card_disjSum, Finset.card_univ, Fintype.card_sum, n] using hN
  · exact hCount
  · exact hR
  · exact hOmit
  · exact hRG
  · exact hDepth
  · exact hRequired
  · exact hFar
  · exact fun p e _ => hMouth p e
  · exact hZero

/-- Construct the positive common projected complement. The regular
atlas comes from the actual layout. The original wall cuts are carried
by the individual native and stationary enclosures. -/
theorem TwoAxisCondition.exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height chartFat : ℕ, clearance ≤ gap → fat ≤ chartFat →
      ∀ {V E J κ σ : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype κ] [Fintype σ]
        (B : HalfOpenLatticeBox 3) (R guard : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3)
        (mesh : ℕ) (_hMesh : 0 < mesh) (L : ProtectedNetworkLayout V E (mesh : ℤ))
        (owner : J → κ) (q : J → Site 3) (side : J → Bool) (remote : J → V)
        (omitted : κ → Finset (Site 3))
        (S : ∀ p, ProjectedReceiverSite Q M a K gap height (R p) (omitted p)),
      let tube (t : J) := nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false
      let lead (t : J) := nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true
      let saved := (Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        (L.innerNetwork ∪ Finset.univ.biUnion (fun t => (lead t).finsetCells))
      let n := 2 * (Fintype.card κ + Fintype.card σ + Fintype.card V + (Fintype.card E + Fintype.card J) +
        Fintype.card V) + 2
      chartFat ≤ mesh →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      StationaryAtlasCuts B 0 mesh chartFat stationary →
      (∀ p, (R p).IsNestedIn (guard p)) → (∀ p, (guard p).IsNestedIn B) →
      (∀ p, (stationary p).IsNestedIn B) →
      (∀ p j, (R p).lower j < (R p).upper j) →
      (∀ p j, (stationary p).lower j < (stationary p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (R p)) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationary p)) →
      (Pairwise fun p r => (guard p).SeparatedBy (guard r) 1) →
      (Pairwise fun p r => (stationary p).SeparatedBy (stationary r) 1) →
      (∀ p r, (R p).SeparatedBy (stationary r) 1) →
      (L.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
          HalfOpenLatticeBox 3).finsetCells) →
      (∀ v j, ((mesh : ℤ) ∣ (L.room v).lower j) ∧ ((mesh : ℤ) ∣ (L.room v).upper j) ∧
        ((mesh : ℤ) ∣ (L.roomCore v).lower j) ∧ ((mesh : ℤ) ∣ (L.roomCore v).upper j)) →
      (∀ e j, ((mesh : ℤ) ∣ (L.corridorCore e).lower j) ∧ ((mesh : ℤ) ∣ (L.corridorCore e).upper j)) →
      (∀ p, Disjoint L.arena (paletteHalo (R p) 1).finsetCells) →
      (∀ p, Disjoint L.arena (paletteHalo (stationary p) 1).finsetCells) →
      (Pairwise fun v u => (L.room v).SeparatedBy (L.room u) (mesh : ℤ)) →
      (∀ t, (S (owner t)).axis = 2 ∧ (S (owner t)).side = side t) →
      (∀ t, L.room (remote t) = placedGridRoom mesh (q t) ∧ L.roomCore (remote t) = placedGridCore mesh (q t)) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (owner t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (owner t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).2 -
        (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).1) →
      (∀ t, (tube t).IsNestedIn (guard (owner t))) →
      (∀ t, Disjoint L.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (stationary p).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      (Nonempty κ ∨ (∀ j, B.lower j < B.upper j)) →
      (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (height : ℤ) ≤ chartFat → (∀ p, (S p).required < chartFat) →
      (∀ p, if (S p).side then B.lower (S p).axis < (R p).lower (S p).axis
        else (R p).upper (S p).axis < B.upper (S p).axis) →
      finiteRegionCharge Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveActualNativeProjectedExterior_of_endpoint_gaps_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap height chartFat hG hF V E J κ σ _ _ _ _ _ B R guard stationary mesh hMesh L owner q side remote omitted S
    tube lead saved n hMeshFat hRCut hSCut hRaw hGuardIn hStatIn hRP hSP hRNonspan hSNonspan hGuard
    hSS hRS hArena hRoomDiv hLinkDiv hRHalo hSHalo hRooms hOwn hRemote hFit hLength hTubeIn hLeadApart hLeadStat
    hLeadPair hLive hCount hNativeCount hOmit hSep hHeight hRequired hFar hZero
  have hAtlasFat : 0 < chartFat := hFat.trans_le hF
  obtain ⟨hRoom, hLink⟩ := L.regularAtlas_of_arena_margin hMesh B chartFat hAtlasFat hArena hRoomDiv hLinkDiv
  have hrawB (p : κ) : (R p).IsNestedIn B := fun j =>
    ⟨(hGuardIn p j).1.trans (hRaw p j).1, (hRaw p j).2.1, (hRaw p j).2.2.trans (hGuardIn p j).2.2⟩
  have hleadB (t : J) : (tube t).IsNestedIn B := fun j =>
    ⟨(hGuardIn (owner t) j).1.trans (hTubeIn t j).1, (hTubeIn t j).2.1,
      (hTubeIn t j).2.2.trans (hGuardIn (owner t) j).2.2⟩
  have roomIn (v : V) : (L.room v).finsetCells ⊆ L.arena :=
    fun _ h => Finset.mem_biUnion.mpr ⟨Sum.inl v, Finset.mem_univ _, h⟩
  have insideHalo (A : HalfOpenLatticeBox 3) : A.finsetCells ⊆ (paletteHalo A 1).finsetCells := by
    intro x hx
    have h := (A.mem_finsetCells_iff x).mp hx
    apply ((paletteHalo A 1).mem_finsetCells_iff x).mpr
    intro j
    have hh := h j
    change A.lower j - 1 ≤ x j ∧ x j < A.upper j + 1
    omega
  have hRegRaw (p : κ) : Disjoint L.arena (R p).finsetCells := (hRHalo p).mono_right (insideHalo (R p))
  have hRegStat (p : σ) : Disjoint L.arena (stationary p).finsetCells := (hSHalo p).mono_right (insideHalo (stationary p))
  obtain ⟨hTubeNode, hTubePair⟩ := L.actualEventTubes_disjoint R guard stationary owner q side hRaw hGuard
    hRegRaw hRegStat hTubeIn hLeadApart hLeadStat hLeadPair
  let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim R stationary) L.room
  have hNodes : Pairwise fun p r => (node p).SeparatedBy (node r) 1 := by
    have hA (v : V) (p : κ) : (L.room v).SeparatedBy (R p) 1 :=
      HalfOpenLatticeBox.separatedBy_one_of_disjoint_rightHalo (hRoom v).2.1 (hRP p)
        ((hRHalo p).mono_left (roomIn v))
    have hB (v : V) (p : σ) : (L.room v).SeparatedBy (stationary p) 1 :=
      HalfOpenLatticeBox.separatedBy_one_of_disjoint_rightHalo (hRoom v).2.1 (hSP p)
        ((hSHalo p).mono_left (roomIn v))
    rintro ((p | p) | v) ((r | r) | u) hn <;> dsimp only [node, Sum.elim_inl, Sum.elim_inr]
    · have hd : (guard p).SeparatedBy (guard r) 1 :=
        hGuard (fun h => hn (congrArg (fun x => Sum.inl (Sum.inl x)) h))
      have hl : (R p).SeparatedBy (guard r) 1 :=
        HalfOpenLatticeBox.SeparatedBy.mono_endpoints hd (fun j => ⟨(hRaw p j).1, (hRaw p j).2.2⟩)
      exact HalfOpenLatticeBox.SeparatedBy.symm
        (HalfOpenLatticeBox.SeparatedBy.mono_endpoints hl.symm (fun j => ⟨(hRaw r j).1, (hRaw r j).2.2⟩))
    · exact hRS p r
    · exact (hA u p).symm
    · exact (hRS r p).symm
    · exact hSS (fun h => hn (congrArg (fun x => Sum.inl (Sum.inr x)) h))
    · exact (hB u p).symm
    · exact hA v r
    · exact hB v r
    · obtain ⟨j, h⟩ := hRooms (fun e => hn (congrArg Sum.inr e))
      have hm : (1 : ℤ) ≤ mesh := Int.ofNat_le.mpr hMesh
      exact ⟨j, h.imp (fun h => by omega) (fun h => by omega)⟩
  have hLCut (t : J) (j : Fin 3) :
      IsCoarseAtlasCut B 0 mesh chartFat j ((lead t).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((lead t).upper j) := by
    apply nativeWideLeadTube_atlasCuts_zero B (R (owner t)) mesh chartFat (q t) (side t) true
    · intro k
      -- Strict margins of the actual placed room are obtained from the arena itself.
      have h := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
        (D := placedGridRoom mesh (q t)) (B := (⟨fun j => B.lower j + (chartFat : ℤ),
          fun j => B.upper j - (chartFat : ℤ)⟩ : HalfOpenLatticeBox 3))
        (by rw [← (hRemote t).1]; exact (hRoom (remote t)).2.1)
        (by rw [← (hRemote t).1]; exact (roomIn (remote t)).trans hArena) k
      exact ⟨h.1, by have hh := h.2.2; change (placedGridRoom mesh (q t)).upper k ≤ B.upper k - (chartFat : ℤ) at hh; omega⟩
    · cases hs : side t
      · simpa [hs] using (hRCut (owner t) 2).2
      · simpa [hs] using (hRCut (owner t) 2).1
  have hNestNode (p : (κ ⊕ σ) ⊕ V) : (node p).IsNestedIn B := by
    rcases p with (p | p) | v
    · exact hrawB p
    · exact hStatIn p
    · exact (hRoom v).1
  have hPosNode (p : (κ ⊕ σ) ⊕ V) (j : Fin 3) : (node p).lower j < (node p).upper j := by
    rcases p with (p | p) | v
    · exact hRP p j
    · exact hSP p j
    · exact (hRoom v).2.1 j
  have hNonspanNode (p : (κ ⊕ σ) ⊕ V) : ProjectedRodExterior.NonspanningTwo B (node p) := by
    rcases p with (p | p) | v
    · exact hRNonspan p
    · exact hSNonspan p
    · exact (hRoom v).2.2.1
  have hROut (p : κ) : (R p).finsetCells ⊆ B.finsetCells \ saved := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hrawB p).finsetCells_subset hx, ?_⟩
    rintro h
    rcases Finset.mem_union.mp h with hs | hl
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hs
      exact Finset.disjoint_left.mp ((hRS p r).disjoint_finsetCells (by norm_num)) hx hr
    · rcases Finset.mem_union.mp hl with hL | hN
      · have hSub : L.innerNetwork ⊆ L.arena := by
          rw [← (L.partition (Int.natCast_pos.mpr hMesh)).2]
          exact Finset.subset_union_right
        exact Finset.disjoint_left.mp (hRegRaw p) (hSub hL) hx
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hN
        have hShell := nativeWideLead_shell (R (owner t)) mesh (q t) (side t) (hLength t)
        have hxT := (hShell.nested (Int.natCast_nonneg mesh)).finsetCells_subset ht
        exact Set.disjoint_left.mp (hTubeNode (Sum.inr t) (Sum.inl (Sum.inl p)))
          (((tube t).mem_finsetCells_iff x).mp hxT) (((R p).mem_finsetCells_iff x).mp hx)
  have hBackground : Nonempty κ ∨
      (B.finsetCells \ (Finset.univ.biUnion (fun i => (node i).finsetCells) ∪
        Finset.univ.biUnion (fun e : E ⊕ J => (e.elim L.corridorCore lead).finsetCells))).Nonempty := by
    by_cases hNative : Nonempty κ
    · exact Or.inl hNative
    have hB := hLive.resolve_left hNative
    letI : IsEmpty κ := not_nonempty_iff.mp hNative
    obtain ⟨x, hx, ⟨j, hj⟩, hStat⟩ := exists_boundary_site_outside_stationary B stationary hB hStatIn hSP hSNonspan hSS
    have hOuter : x ∉ L.arena := by
      intro hxL
      have h := ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp (hArena hxL)) j
      change B.lower j + (chartFat : ℤ) ≤ x j ∧ x j < B.upper j - (chartFat : ℤ) at h
      have hp := Int.natCast_pos.mpr hAtlasFat
      omega
    refine Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨hx, ?_⟩⟩
    rintro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
      rcases p with (p | p) | v
      · exact isEmptyElim p
      · exact hStat p hp
      · exact hOuter (roomIn v hp)
    · obtain ⟨e | t, _, h⟩ := Finset.mem_biUnion.mp hu
      · have hc := ((L.corridorShell e).nested (Int.natCast_nonneg mesh)).finsetCells_subset h
        exact hOuter (Finset.mem_biUnion.mpr ⟨Sum.inr e, Finset.mem_univ _, hc⟩)
      · exact isEmptyElim (owner t)
  refine fill gap height chartFat hG hF B R stationary mesh hMesh L owner q side remote omitted S hMeshFat
    ?_ hNestNode hPosNode hNonspanNode hNodes hOwn hRemote hFit hLength ?_ hTubeNode hTubePair hBackground
    hCount hNativeCount hROut hOmit hSep hHeight hRequired hFar hZero
  · obtain ⟨A, hStat⟩ := hSCut
    apply A.endpoint_gaps
    rintro ((((p | p) | v) | (e | t)) | v) _ j
    · exact ⟨A.regular _ _ (hRCut p j).1, A.regular _ _ (hRCut p j).2⟩
    · exact hStat p j
    · exact ⟨A.regular _ _ ((hRoom v).2.2.2.1 j).1, A.regular _ _ ((hRoom v).2.2.2.1 j).2⟩
    · exact ⟨A.regular _ _ ((hLink e).2 j).1, A.regular _ _ ((hLink e).2 j).2⟩
    · exact ⟨A.regular _ _ (hLCut t j).1, A.regular _ _ (hLCut t j).2⟩
    · exact ⟨A.regular _ _ ((hRoom v).2.2.2.2 j).1, A.regular _ _ ((hRoom v).2.2.2.2 j).2⟩
  · rintro (e | t)
    · exact (hLink e).1
    · exact hleadB t

end ContinuousRectangleTilings
