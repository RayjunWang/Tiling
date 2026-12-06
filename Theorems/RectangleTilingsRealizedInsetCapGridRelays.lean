import Theorems.RectangleTilingsInsetLiteralCapPartition
import Theorems.RectangleTilingsSelectedCapCornerReservedBand
import Theorems.RectangleTilingsPositiveSelectedCapEscapeWithLead
import Theorems.RectangleTilingsCapCornerLeadLateral

/-! An actual phase cap is partitioned before any late escape is selected.
Each uncovered corner then receives an inward phased, positive export. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours

theorem TwoAxisCondition.exists_realizedInsetCapGridRelays_three {P : Finset (Box 3)}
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
      (phase : Site 2) (mesh : ℕ+) (rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin : ℕ)
      (cut start finish : ℤ) (capHeight : ℕ) (upper : Bool),
    let U := tailLatticeBox A
    let cap := inwardCapPrism cut capHeight (!upper) U
    let total := height + lead + outputHeight
    let cornerReach := reach N mesh rodBound wide geometryGap + ((2 * (mesh : ℕ) + 3 * (mesh : ℕ) + wide + margin : ℕ) : ℤ) +
      3 * (mesh : ℤ) + wide
    (capHeight = 0 ∨ depth ≤ capHeight) → meshMin ≤ (mesh : ℕ) → (M : ℕ) ∣ (mesh : ℕ) →
    (∀ j, (mesh : ℤ) ≤ B.lower j - U.lower j ∧ (mesh : ℤ) ≤ U.upper j - B.upper j) →
    (∀ j, B.lower j - U.lower j < ((2 * (mesh : ℕ) : ℕ) : ℤ) ∧
      U.upper j - B.upper j < ((2 * (mesh : ℕ) : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ i ∈ I, ((R i).upper 0 ≤ cap.lower 0 ∨ cap.upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R i).upper 0) →
    (∀ i ∈ I, (R i).lower 0 ≤ cap.lower 0 → cap.upper 0 ≤ (R i).upper 0 →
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
    start ≡ cut [ZMOD (M : ℤ)] →
    (if upper then finish + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ start) →
    ((((J.card + 1) * ((total + rodBound + 2 * geometryGap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start →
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
  obtain ⟨D, hD, positive⟩ := hP.exists_positiveSelectedCapEscapeWithLead_three
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMin, positive⟩ := positive M hM hDM
  obtain ⟨gridMin, grid⟩ := hP.exists_insetLiteralCapPartition_three M hM
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, depth, faceMin, columnMin, fat, clear, hDepth, hFaceMin, hColumnMin, hFat, hClear, positive⟩ :=
    positive a ha haM
  refine ⟨K, max gridMin depth, max gridMin faceMin, columnMin, fat, clear,
    hDepth.trans_le (le_max_right _ _), hFaceMin.trans_le (le_max_right _ _), hColumnMin, hFat, hClear, ?_⟩
  intro ι ν I R J F own A B phase mesh rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin
    cut start finish capHeight upper U cap total cornerReach hCap hMesh hMeshPeriod
    hInset hCore hPhase hSpan hShape hReserve hOrder hRod hGuard hCount hHeight hLead hOutputHeight
    hWideDiv hMarginDiv hClearLate hOut hHL hWL hBRoom hEarlyLate hMargin hStartPhase hColumn hBandRoom
  rcases hCap with hZero | hCap
  · subst capHeight
    refine ⟨InsetLiteralCapPartition.empty P U B I R phase mesh cut upper, ?_⟩
    intro C
    exact (Finset.notMem_empty C.val C.property).elim
  obtain ⟨S⟩ := grid U B I R phase mesh mesh.pos ((le_max_left _ _).trans hMesh) hMeshPeriod
    hInset hCore hPhase hSpan cut capHeight upper (Or.inr ((le_max_left _ _).trans hCap)) hShape hReserve
  refine ⟨S, ?_⟩
  intro C
  obtain ⟨hGrid, hCorner, hC⟩ := S.corner_data C.val C.property
  have hB : B.IsNestedIn U := by
    intro j
    have hh := hInset j
    have hw := hSpan j
    have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
    push_cast at hw
    exact ⟨by omega, by omega, by omega⟩
  have hCore' (j : Fin 2) : B.lower j - A.lower j.succ ≤ ((2 * (mesh : ℕ) : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j ≤ ((2 * (mesh : ℕ) : ℕ) : ℤ) := ⟨(hCore j).1.le, (hCore j).2.le⟩
  obtain ⟨band, q, hBand, hEnd, hZPhase, hCol, hTurn, hQ, hInside, hNear, hAvoid⟩ :=
    exists_selectedCapCornerReservedBand J F own A B C.val M mesh mesh rodBound N height wide lead outputHeight
      earlyGap geometryGap margin (2 * (mesh : ℕ)) fat columnMin cut start finish upper hCount hHeight hLead hOutputHeight
      hOrder hRod (fun j => ⟨(hCorner j).1, (hCorner j).2.2⟩) hGuard hB hC
      (fun j => (hPhase j).2.trans (hPhase j).1.symm) hWideDiv hMarginDiv hCore' hBRoom hEarlyLate hMargin
      hStartPhase hColumn hBandRoom
  let z := capEscapeTurnStart band lead outputHeight upper
  let lowerWall := decide (C.val.lower 1 = A.lower 2)
  have hTurn' : if lowerWall then C.val.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.val.lower 1 := by
    have h : (0 : ℤ) ≤ fat := Int.natCast_nonneg _
    change (if lowerWall then C.val.upper 1 + (fat : ℤ) ≤ q 1
      else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.val.lower 1) at hTurn
    by_cases hc : C.val.lower 1 = A.lower 2 <;> simp [lowerWall, hc] at hTurn ⊢ <;> omega
  obtain ⟨hCell, hFar⟩ := capEscapeLead_lateral_contained C.val q cut z height wide lead outputHeight upper lowerWall
    (fun j => (hC j).2.1) hTurn'
  have hQPhase (j : Fin 2) : q j ≡ phase j [ZMOD (mesh : ℤ)] ∧
      q j + (wide : ℤ) ≡ phase j [ZMOD (mesh : ℤ)] := by
    have hM : (margin : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hMarginDiv)
    have hW : (wide : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hWideDiv)
    have h0 : q j ≡ phase j [ZMOD (mesh : ℤ)] := (hQ j).2.2.trans
      (by simpa only [add_zero] using (hPhase j).1.add hM)
    exact ⟨h0, by simpa only [add_zero] using h0.add hW⟩
  have hQCut (j : Fin 2) : q j ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh ∧
      q j + (wide : ℤ) ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh := by
    have hh := hInset j
    have hq := (hQ j).1
    have hu := (hQ j).2.1
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
    constructor <;> apply wallTrimmedGridCuts_mem_of_interior <;> first
      | exact (hQPhase j).1
      | exact (hQPhase j).2
      | omega
  have hGrid' := capEscapeLead_lateral_grid C.val q cut z height wide lead upper lowerWall
    (fun j => wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh)
    (fun j => ⟨(Finset.mem_filter.mp (hGrid j).1).1, (Finset.mem_filter.mp (hGrid j).2.1).1⟩) hQCut
  obtain ⟨hBodyCharge, hPositive⟩ :=
    positive lateGap outputHeight hClearLate hOut C.val q cut z capHeight height wide lead upper lowerWall
      ((le_max_right _ _).trans hCap)
      (fun j => (Int.ofNat_le.mpr ((le_max_right _ _).trans hMesh)).trans (hCorner j).2.1)
      hHL hWL hCol hTurn hZPhase hHeight hLead
  refine ⟨band, q, hBand, hEnd, (fun j => ⟨(hQ j).1, (hQ j).2.1⟩), hTurn, hInside, hNear,
    hCell, hFar, hGrid', ?_, hBodyCharge, hAvoid, hPositive⟩
  exact capEscapeLeadCell_normal_phases C.val q cut z height wide lead M upper lowerWall hZPhase hHeight hLead

end ContinuousRectangleTilings

