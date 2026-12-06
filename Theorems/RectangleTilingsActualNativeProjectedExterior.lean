import Theorems.RectangleTilingsNativeLeadCommonContacts
import Theorems.RectangleTilingsProjectedExteriorFatFloor
import Theorems.RectangleTilingsCohortNetworkLedger

/-! Tile the actual projected common exterior of the complete native and regular band. -/
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 18500
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Fill the precise projected complement of actual native nodes,
stationary reserves and the entire regular layout. The proof discovers
the atlas, its corner receiver cells and their positive packet tilings.
The core-width and quantifier order allow a late common mesh. -/
theorem TwoAxisCondition.exists_positiveActualNativeProjectedExterior_three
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
      let n := 2 * (Fintype.card κ + Fintype.card σ + Fintype.card V + (Fintype.card E + Fintype.card J) +
        Fintype.card V) + 2
      let late := L.innerNetwork ∪ Finset.univ.biUnion fun t =>
        (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true).finsetCells
      let saved := (Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪ late
      let background := B.finsetCells \ (Finset.univ.biUnion (fun i => (node i).finsetCells) ∪
        Finset.univ.biUnion (fun e => (core e).finsetCells))
      chartFat ≤ mesh → (∀ j, (chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ i j, IsCoarseAtlasCut B 0 mesh chartFat j ((atlasBox i).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((atlasBox i).upper j)) →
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
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveRegularProjectedExterior_from_sites_with_fat_floor_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap height chartFat hGap hFloor V E J κ σ _ _ _ _ _ B R stationary mesh hMesh L owner q side remote omitted S
    node outer core atlasBox n late saved background hMeshFat hAmbient hCut hNest hPos hNonspan hApart hOwn hRoom hFit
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
    outer core axis (fun _ => (mesh : ℤ)) 0 mesh omitted S
  · exact hMeshFat
  · exact hAmbient
  · exact fun i _ j => hCut i j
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

end ContinuousRectangleTilings
