import Theorems.RectangleTilingsActualTwoSidedCombRegistry
import Theorems.RectangleTilingsActualTwoSidedEventAtlas

/-! Select the physical leads, private array rooms, and common regular cohort network. -/
set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

private theorem exact_cells_in_halo (B : HalfOpenLatticeBox 3) : B.cells ⊆ (paletteHalo B 1).cells := by
  intro x hx j
  have h := hx j
  change B.lower j - 1 ≤ x j ∧ x j < B.upper j + 1
  omega

/-- The normal lead positions are chosen after the actual native
receivers have been fixed. Their original tangent labels are retained.
The same protected registry is used for every ordinary cohort and array room. -/
theorem exists_constructedRegularEventAtlas {ι σ : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R guard : ↥S → HalfOpenLatticeBox 3)
    (stationary : σ → HalfOpenLatticeBox 3) (long : σ → Fin 3)
    (mesh chartFat minimum rawWidth rawGuard stationaryWidth allocatedRay roomMargin : ℕ) (hMesh : 0 < mesh)
    (old : Slot S level len start top → Site 3) (side : Slot S level len start top → Bool)
    (compartment : Cut S level len start top → HalfOpenLatticeBox 3) :
    let own := eventOwner S level len start top
    let rawHalo (v : ↥S) := paletteHalo (R v) (rawGuard + 1)
    let statHalo (p : σ) := paletteHalo (stationary p) 1
    let O := (Finset.univ : Finset σ)
    let nSlots := Fintype.card (Slot S level len start top)
    let nCuts := Fintype.card (Cut S level len start top)
    let size := max rawWidth stationaryWidth
    let nObs := Fintype.card ↥S + Fintype.card σ
    let deck := nCuts + nObs * size + nSlots * rawWidth + (nSlots + nCuts)
    let spine := 1 + nObs * size + (nSlots + nCuts)
    let reserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
    let inset := (chartFat : ℤ) + gridPitch mesh
    let compliant (Q : HalfOpenLatticeBox 3) :=
      ∀ j, B.lower j + inset ≤ Q.lower j ∧ Q.upper j + inset ≤ B.upper j
    (∀ v, (R v).IsNestedIn (guard v)) → (∀ v, (guard v).IsNestedIn B) →
    (∀ v j, (rawHalo v).upper j - (rawHalo v).lower j ≤ (rawWidth : ℤ)) →
    (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
    (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (old t)).lower j ∧
      (placedGridRoom mesh (old t)).upper j ≤ (R (own t)).upper j) →
    (∀ t j, j ≠ (2 : Fin 3) → old t j ∉ stationaryLeadBans O statHalo long mesh j) →
    Function.Injective (fun t => old t 1) →
    minimum + (Fintype.card ↥S * rawWidth + Fintype.card σ * stationaryWidth + nSlots + 1) *
      (4 * mesh) + 3 * mesh ≤ allocatedRay →
    (∀ t, (nativeFarReceiver (R (own t)) (side t) allocatedRay).IsNestedIn (guard (own t))) →
    inset ≤ (minimum : ℤ) →
    (∀ t, if side t then B.lower 2 + inset ≤ (guard (own t)).lower 2
      else (guard (own t)).upper 2 + inset ≤ B.upper 2) →
    (∀ t j, j ≠ (2 : Fin 3) → B.lower j + inset ≤ (placedGridRoom mesh (old t)).lower j ∧
      (placedGridRoom mesh (old t)).upper j + inset ≤ B.upper j) →
    (∀ j, 2 * (chartFat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
    (∀ z, compliant (compartment z)) →
    (∀ z j, 2 * (roomMargin : ℤ) + ((nCuts : ℤ) + (nObs * size + nSlots : ℕ) + 3) * gridPitch mesh ≤
      (compartment z).upper j - (compartment z).lower j) →
    ∃ (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
      (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
      (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃ ↥(cohortCombMembers S level len start top z))
      (hPair : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena),
    let layout := commonTwoSidedCohortLayout S level len start top W order side mesh hMesh hPair
    let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) false
    (∀ t j, j ≠ (2 : Fin 3) → q t j = old t j) ∧
    (∀ z j, (W z).roomSite (terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) ∧
    (∀ z j, (compartment z).lower j + (roomMargin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
      (placedGridRoom mesh (array z)).upper j + (roomMargin : ℤ) ≤ (compartment z).upper j) ∧
    (layout.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
      HalfOpenLatticeBox 3).finsetCells) ∧
    (∀ v, Disjoint layout.arena (rawHalo v).finsetCells) ∧ (∀ p, Disjoint layout.arena (statHalo p).finsetCells) ∧
    (∀ t, (tube t).IsNestedIn (guard (own t))) ∧
    (∀ t, (minimum : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).2 -
      (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).1) ∧
    (∀ t, Disjoint layout.arena (tube t).finsetCells) ∧
    (∀ t p, Disjoint (tube t).cells (stationary p).cells) ∧
    Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells := by
  classical
  intro own rawHalo statHalo O nSlots nCuts size nObs deck spine reserve inset compliant
    hRG hGB hRaw hStat hTang hBan hInj hRay hRayFit hMin hNormal hTangentInset hAmbient hComp hCompWidth
  obtain ⟨q, hX, _, hSame, hQRay, hOuter, hAvoid, hApart⟩ :=
    exists_protectedNativeLeadSites_in_outerGuards_withRawRegistry B R rawHalo guard own mesh minimum rawWidth stationaryWidth
      allocatedRay old side O statHalo long hMesh hRG hGB (fun v => hRaw v 2) (fun p _ => hStat p)
      hTang hBan hInj (by simpa only [O, Finset.card_univ, nSlots] using hRay) hRayFit
  let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) false
  have hQ (t : Slot S level len start top) : compliant (placedGridRoom mesh (q t)) := by
    intro j
    by_cases hj : j = 2
    · subst j
      have hNext := (hOuter t).1 2
      have hV := hRG (own t) 2
      have hA := hGB (own t) 2
      have hFar := hNormal t
      have hLen := (hOuter t).2.2
      change (minimum : ℤ) ≤ (tube t).upper 2 - (tube t).lower 2 at hLen
      change B.lower 2 + inset ≤ (placedGridRoom mesh (q t)).lower 2 ∧
        (placedGridRoom mesh (q t)).upper 2 + inset ≤ B.upper 2
      cases s : side t
      all_goals
        simp only [tube, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab,
          s, Bool.false_eq_true, if_false, if_true, Function.update_self] at hLen hFar
        omega
    · have h := hTangentInset t j hj
      change B.lower j + inset ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j + inset ≤ B.upper j
      simpa only [placedGridRoom, hSame t j hj] using h
  have hTang0 (t : Slot S level len start top) :
      (R (own t)).lower 0 ≤ (placedGridRoom mesh (q t)).lower 0 ∧
      (placedGridRoom mesh (q t)).upper 0 ≤ (R (own t)).upper 0 := by
    simpa only [placedGridRoom, hSame t 0 (by decide)] using hTang t 0 (by decide)
  obtain ⟨grid, hGrid, array, W, order, hLabel, hArray, hGridFit, hPair, hRegistry, hTube⟩ :=
    exists_actualProtectedTwoSidedCohortComb_withRawRegistry S level len start top B mesh chartFat roomMargin rawWidth
      stationaryWidth hMesh R rawHalo own old q side compartment O statHalo long
      (fun v j => by
        have h := hRaw v j
        simp [rawHalo, paletteHalo] at h
        omega)
      hRaw (fun p _ => hStat p) hSame hX (fun t => hBan t 1 (by decide)) hQRay hTang0
      (by simpa only [Finset.card_disjSum, O, Finset.card_univ, nSlots, nCuts, nObs, size, deck, spine, reserve]
        using hAmbient) (by simpa only [compliant, inset, add_assoc] using hQ)
      (by simpa only [compliant, inset, add_assoc] using hComp)
      (by simpa only [Finset.card_disjSum, O, Finset.card_univ, nSlots, nCuts, nObs, size] using hCompWidth)
  have hRegistry' (z : Cut S level len start top) :
      Disjoint ((W z).physical mesh hMesh).arena
        (((Finset.univ : Finset ↥S).disjSum (Finset.univ : Finset σ)).biUnion fun p =>
          (((Sum.elim rawHalo statHalo p).reindex cohortRoutingAxes).finsetCells)) := by
    simpa only [O] using hRegistry z
  obtain ⟨hInset, _, _, hRR, hSS, _, _, _, hTube'⟩ :=
    actualTwoSidedEventAtlas_readback S level len start top B grid mesh chartFat hMesh W order q side array R rawGuard stationary
      hPair hLabel hGrid hGridFit hRegistry' hTube
  refine ⟨q, array, W, order, hPair, hSame, hLabel, hArray, hInset, hRR, hSS,
    (fun t => (hOuter t).2.1), ?_, hTube', ?_, ?_⟩
  · intro t
    simpa only [tube, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_self] using (hOuter t).2.2
  · intro t p
    exact ((hAvoid t p (Finset.mem_univ p)).mono Set.subset_union_right (exact_cells_in_halo _))
  · intro t u hne
    exact (hApart hne).disjoint_finsetCells (Int.natCast_nonneg _)

end ContinuousRectangleTilings.LiteralCohortTags

