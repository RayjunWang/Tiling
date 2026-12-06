import Theorems.RectangleTilingsBilateralCapBandIntervals

/-! Select both literal cap catalogues and all their phased producers
from the common early constants and one actual pair of inward bands. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours

theorem TwoAxisCondition.exists_realizedBilateralInsetCapRelays_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth meshMin columnMin fat clear : ℕ,
      0 < depth ∧ 0 < meshMin ∧ 0 < columnMin ∧ 0 < fat ∧ 0 < clear ∧
    ∀ {ι ν : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
      (J : Finset ν) (F : ν → HalfOpenLatticeBox 3) (own : ν → Fin 3)
      (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
      (phase : Site 2) (mesh : ℕ+) (rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin middleGap : ℕ)
      (lo hi : ℤ),
    let U := tailLatticeBox A
    let total := height + lead + outputHeight
    let allowance := (J.card + 1) * ((total + rodBound + 2 * geometryGap + 1) * (M : ℕ))
    let cornerReach := reach N mesh rodBound wide geometryGap +
      ((2 * (mesh : ℕ) + 3 * (mesh : ℕ) + wide + margin : ℕ) : ℤ) + 3 * (mesh : ℤ) + wide
    let depthAt := phaseCapSideDepth A lo hi
    let cutAt := phaseCapSideCut lo hi
    let cap := fun b => inwardCapPrism (cutAt b) (depthAt b) (!b) U
    (∀ b : Bool, depthAt b = 0 ∨ depth ≤ depthAt b) → meshMin ≤ (mesh : ℕ) → (M : ℕ) ∣ (mesh : ℕ) →
    (∀ j, (mesh : ℤ) ≤ B.lower j - U.lower j ∧ (mesh : ℤ) ≤ U.upper j - B.upper j) →
    (∀ j, B.lower j - U.lower j < ((2 * (mesh : ℕ) : ℕ) : ℤ) ∧
      U.upper j - B.upper j < ((2 * (mesh : ℕ) : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ b : Bool, ∀ i ∈ I, ((R i).upper 0 ≤ (cap b).lower 0 ∨ (cap b).upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ (cap b).lower 0 ∧ (cap b).upper 0 ≤ (R i).upper 0) →
    (∀ b : Bool, ∀ i ∈ I, (R i).lower 0 ≤ (cap b).lower 0 → (cap b).upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts U B phase mesh j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts U B phase mesh j) →
    (∀ r ∈ J, (F r).lower 0 ≤ (F r).upper 0) →
    (∀ r ∈ J, ∀ j ≠ own r, (F r).upper j - (F r).lower j ≤ (rodBound : ℤ)) →
    (∀ r ∈ J, ∀ j ≠ own r, A.lower j + ((3 * (mesh : ℕ) + earlyGap : ℕ) : ℤ) ≤ (F r).lower j ∧
      (F r).upper j + ((3 * (mesh : ℕ) + earlyGap : ℕ) : ℤ) ≤ A.upper j) →
    J.card ≤ N → (M : ℕ) ∣ height → (M : ℕ) ∣ lead → (M : ℕ) ∣ outputHeight →
    (mesh : ℕ) ∣ wide → (mesh : ℕ) ∣ margin →
    clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    max fat (a * (M : ℕ) + lateGap) ≤ height →
    max fat (projectedOutletWindowWidth M a K lateGap) ≤ wide →
    (∀ j, 2 * reach N mesh rodBound wide geometryGap + (wide : ℤ) + 2 * (margin : ℤ) ≤ B.upper j - B.lower j) →
    earlyGap ≤ geometryGap → 3 * (mesh : ℕ) + fat ≤ margin →
    hi ≡ lo [ZMOD (M : ℤ)] →
    ((2 * ((M : ℕ) * (columnMin + allowance)) + middleGap : ℕ) : ℤ) ≤ hi - lo →
    ∃ L V : EventInterval,
      lo ≤ L.lower ∧ L.upper + (middleGap : ℤ) ≤ V.lower ∧ V.upper ≤ hi ∧
      L.upper - lo = ((M : ℕ) * (columnMin + allowance) : ℕ) ∧
      hi - V.lower = ((M : ℕ) * (columnMin + allowance) : ℕ) ∧
      ∀ upper : Bool,
        let cut := cutAt upper
        let capHeight := depthAt upper
        let start := if upper then V.lower else L.lower
        let finish := if upper then V.upper else L.upper
        ∃ S : InsetLiteralCapPartition P U B I R phase mesh cut capHeight upper,
          ∀ C : ↥S.corners, ∃ (band : ℤ) (q : Site 2),
            let z := capEscapeTurnStart band lead outputHeight upper
            let lowerWall := decide (C.val.lower 1 = A.lower 2)
            let cell := capEscapeLeadCell C.val q cut z height wide lead upper lowerWall
            let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
            let envelope := capEscapeEnvelope C.val q wide
            start ≤ band ∧ band + (total : ℤ) ≤ finish ∧
            (∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) ∧
            (if lowerWall then C.val.upper 1 + (fat : ℤ) ≤ q 1
              else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.val.lower 1) ∧
            (square wide q).IsNestedIn B ∧ NearSameCapCorner U C.val envelope cornerReach ∧
            (∀ v, (tailLatticeBox (cell v)).IsNestedIn envelope) ∧
            (tailLatticeBox ((cell 3).farLayerBox 0 upper outputHeight)).IsNestedIn envelope ∧
            (∀ v j, (cell v).lower j.succ ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh ∧
              (cell v).upper j.succ ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh) ∧
            (∀ v, (cell v).lower 0 ≡ cut [ZMOD (M : ℤ)] ∧ (cell v).upper 0 ≡ cut [ZMOD (M : ℤ)]) ∧
            finiteRegionCharge P body = 0 ∧
            (∀ r ∈ J, (cell 0).SeparatedBy (F r) (earlyGap : ℤ) ∧ (cell 1).SeparatedBy (F r) (earlyGap : ℤ) ∧
              (cell 2).SeparatedBy (F r) (geometryGap : ℤ) ∧ (cell 3).SeparatedBy (F r) (geometryGap : ℤ) ∧
              ((cell 3).farLayerBox 0 upper outputHeight).SeparatedBy (F r) (geometryGap : ℤ)) ∧
            ∃ X : ExteriorReceiver P M a K lateGap (cell 3),
              X.source = cell 3 ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
              (∀ j : Fin 2, (cell 3).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
                X.frame.frame.box.upper j.succ ≤ (cell 3).upper j.succ) ∧
              FiniteRegionTiling P (((inwardCapPrism cut capHeight (!upper) C.val).finsetCells ∪ body) ∪ X.output) ∧
              finiteRegionCharge P X.output = -finiteRegionCharge P (inwardCapPrism cut capHeight (!upper) C.val).finsetCells := by
  obtain ⟨D, hD, fill⟩ := hP.exists_realizedInsetCapGridRelays_three
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, depth, meshMin, columnMin, fat, clear, hDepth, hMeshMin, hColumnMin, hFat, hClear, fill⟩ :=
    fill a ha haM
  refine ⟨K, depth, meshMin, columnMin, fat, clear, hDepth, hMeshMin, hColumnMin, hFat, hClear, ?_⟩
  intro ι ν I R J F own A B phase mesh rodBound N height wide lead outputHeight earlyGap lateGap geometryGap
    margin middleGap lo hi U total allowance cornerReach depthAt cutAt cap
    hCap hMesh hMmesh hInset hNear hPhase hSpan hRShape hReserve hOrder hRod hGuard hCount hHeight hLead hOutput
    hWideDiv hMarginDiv hClearLate hOut hH hWide hBRoom hEarly hMargin hCuts hRoom
  obtain ⟨L, V, hL, hLPhase, hV, hVPhase, hLRoom, hVRoom, hGap, hLReach, hVReach⟩ :=
    exists_bilateralCapBandIntervals M lo hi columnMin allowance middleGap hCuts hRoom
  have hC : (0 : ℤ) ≤ columnMin := Int.natCast_nonneg _
  refine ⟨L, V, by omega, hGap, by omega, hLReach, hVReach, ?_⟩
  intro upper cut capHeight start finish
  have hs : start ≡ cut [ZMOD (M : ℤ)] := by
    cases upper
    · exact hLPhase
    · exact hVPhase
  have hc : if upper then finish + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ start := by
    cases upper
    · exact hL
    · exact hV
  have hb : (allowance : ℤ) ≤ finish - start := by
    cases upper
    · exact hLRoom
    · exact hVRoom
  exact fill I R J F own A B phase mesh rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin
    cut start finish capHeight upper (hCap upper) hMesh hMmesh hInset hNear hPhase hSpan (hRShape upper) (hReserve upper)
    hOrder hRod hGuard hCount hHeight hLead hOutput hWideDiv hMarginDiv hClearLate hOut hH hWide hBRoom
    hEarly hMargin hs hc hb

end ContinuousRectangleTilings

