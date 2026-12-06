import Theorems.RectangleTilingsActualEventTubeDisjointness
import Theorems.RectangleTilingsRegularEventAtlasReadback
import Theorems.RectangleTilingsNativeForeignClearance

/-! Positive projected event complement from the literal guarded room and tube layout. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Construct the positive common projected complement. The regular
atlas comes from the actual layout. The original wall cuts are carried
by the individual native and stationary enclosures. -/
theorem TwoAxisCondition.exists_positiveGuardedProjectedEventExterior_three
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
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((stationary p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((stationary p).upper j)) →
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
      Nonempty κ → (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (height : ℤ) ≤ chartFat → (∀ p, (S p).required < chartFat) →
      (∀ p, if (S p).side then B.lower (S p).axis < (R p).lower (S p).axis
        else (R p).upper (S p).axis < B.upper (S p).axis) →
      finiteRegionCharge Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveActualNativeProjectedExterior_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap height chartFat hG hF V E J κ σ _ _ _ _ _ B R guard stationary mesh hMesh L owner q side remote omitted S
    tube lead saved n hMeshFat hAmbient hRCut hSCut hRaw hGuardIn hStatIn hRP hSP hRNonspan hSNonspan hGuard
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
  refine fill gap height chartFat hG hF B R stationary mesh hMesh L owner q side remote omitted S hMeshFat hAmbient
    ?_ hNestNode hPosNode hNonspanNode hNodes hOwn hRemote hFit hLength ?_ hTubeNode hTubePair (Or.inl hLive)
    hCount hNativeCount hROut hOmit hSep hHeight hRequired hFar hZero
  · rintro ((((p | p) | v) | (e | t)) | v) j
    · exact hRCut p j
    · exact hSCut p j
    · exact (hRoom v).2.2.2.1 j
    · exact (hLink e).2 j
    · exact hLCut t j
    · exact (hRoom v).2.2.2.2 j
  · rintro (e | t)
    · exact (hLink e).1
    · exact hleadB t

end ContinuousRectangleTilings

