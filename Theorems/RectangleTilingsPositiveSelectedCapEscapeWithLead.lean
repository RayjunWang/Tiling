import Theorems.RectangleTilingsActualCapFourCellRelay
import Theorems.RectangleTilingsCapCornerLeadGeometry
import Theorems.RectangleTilingsCapCornerLeadPhases
import Theorems.RectangleTilingsPhaseAlignedNativeCharge

/-! Tile the literal cap and its selected four-cell escape through the
outgoing face of the extended receiver. The extra lead is periodic. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positiveSelectedCapEscapeWithLead_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth meshMin columnMin fat clear : ℕ,
      0 < depth ∧ 0 < meshMin ∧ 0 < columnMin ∧ 0 < fat ∧ 0 < clear ∧
    ∀ lateGap outputHeight : ℕ, clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    ∀ (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
      (capHeight height wide lead : ℕ) (upper lowerWall : Bool),
    depth ≤ capHeight → (∀ j, (meshMin : ℤ) ≤ C.upper j - C.lower j) →
    max fat (a * (M : ℕ) + lateGap) ≤ height →
    max fat (projectedOutletWindowWidth M a K lateGap) ≤ wide →
    (if upper then z + (height : ℤ) + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ z) →
    (if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1
      else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1) →
    z ≡ cut [ZMOD (M : ℤ)] → (M : ℕ) ∣ height → (M : ℕ) ∣ lead →
    let cap := inwardCapPrism cut capHeight (!upper) C
    let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
    let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
    finiteRegionCharge P body = 0 ∧
    ∃ X : ExteriorReceiver P M a K lateGap (cell 3),
      X.source = cell 3 ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
      (∀ j : Fin 2, (cell 3).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ (cell 3).upper j.succ) ∧
      FiniteRegionTiling P ((cap.finsetCells ∪ body) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P cap.finsetCells := by
  obtain ⟨D, hD, relay⟩ := hP.exists_positiveInsetCapFourCellRelay_three
  refine ⟨D, hD, ?_⟩
  intro M hM hD
  obtain ⟨minimum, hMin, relay⟩ := relay M hM hD
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, depth, faceWidth, oldHeight, fat, clear, hDepth, hFace, hOldHeight, hFat, hClear, _, relay⟩ :=
    relay a ha haM
  let meshMin := max fat faceWidth
  let columnMin := max fat (oldHeight + clear)
  refine ⟨K, depth, meshMin, columnMin, fat, clear, hDepth, hFace.trans_le (le_max_right _ _),
    hFat.trans_le (le_max_left _ _), hFat, hClear, ?_⟩
  intro lateGap outputHeight hGap hOut C q cut z capHeight height wide lead upper lowerWall hCap hMesh
    hHeight hWide hColumn hTurn hPhase hPeriod hLead cap cell body
  have hColFatZ : (fat : ℤ) ≤ columnMin := Int.ofNat_le.mpr (le_max_left _ _)
  have hColOldZ : ((oldHeight + clear : ℕ) : ℤ) ≤ columnMin := Int.ofNat_le.mpr (le_max_right _ _)
  have hCol : if upper then z + (height : ℤ) + fat ≤ cut else cut + (fat : ℤ) ≤ z := by
    cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hColumn ⊢ <;> omega
  have hDir : if upper then z + (height : ℤ) ≤ cut else cut ≤ z := by
    cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hCol ⊢ <;> omega
  let dZ := if upper then cut - (z + (height : ℤ)) else z - cut
  let columnDepth := dZ.toNat
  have hDepthZ : ((oldHeight + clear : ℕ) : ℤ) ≤ dZ := by
    push_cast at hColOldZ ⊢
    cases upper <;> simp only [dZ, Bool.false_eq_true, if_false, if_true] at hColumn ⊢ <;> omega
  have hCast : (columnDepth : ℤ) = dZ :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hDepthZ)
  have hClock : oldHeight + clear ≤ columnDepth := by exact_mod_cast hCast ▸ hDepthZ
  let buffer := columnDepth - oldHeight
  have hBuffer : clear ≤ buffer := by dsimp only [buffer]; omega
  have hDepthEq : oldHeight + buffer = columnDepth := by dsimp only [buffer]; omega
  have hColEq : cell 0 = inwardCapPrism cut (oldHeight + buffer) upper C := by
    rw [hDepthEq]
    simp only [cell, capEscapeLeadCell, show (0 : Fin 4) ≠ 3 by decide, if_false]
    apply capEscapeInitialColumn_eq_inward
    rw [hCast]
    cases upper <;> simp only [dZ, Bool.false_eq_true, if_false, if_true] <;> omega
  have hFatC (j : Fin 2) : (fat : ℤ) ≤ C.upper j - C.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hMesh j)
  have hSelf : C.IsNestedIn C := fun j => ⟨le_rfl,
    sub_nonneg.mp ((Int.natCast_nonneg fat).trans (hFatC j)), le_rfl⟩
  have hTurn0 : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1 := by
    cases lowerWall <;> simp only [Bool.false_eq_true, if_false, if_true] at hTurn ⊢ <;> omega
  have hPair : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells := by
    intro v w hne
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (capEscapeLeadCell_pairwise C q cut z height wide lead upper lowerWall hDir hTurn0 hne)
      (((cell v).mem_finsetCells_iff u).mpr hu) (((cell w).mem_finsetCells_iff u).mpr hv)
  obtain ⟨h01, h12, h23⟩ := capEscapeLeadCell_contacts C q cut z height wide lead fat upper lowerWall
    ((le_max_left _ _).trans hHeight) ((le_max_left _ _).trans hWide) hFatC
  have hCells := capEscapeLeadCell_fat C q cut z height wide lead fat upper lowerWall
    ((le_max_left _ _).trans hHeight) ((le_max_left _ _).trans hWide) hFatC hCol hTurn
  have hFinalDepth : ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ (cell 3).upper 0 - (cell 3).lower 0 := by
    change _ ≤ (capEscapeLeadTail q z height wide lead upper).upper 0 -
      (capEscapeLeadTail q z height wide lead upper).lower 0
    have he := capEscapeLeadTail_endpoints q z height wide lead upper
    rw [he.1, he.2.1]
    have hh : ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ height :=
      Int.ofNat_le.mpr ((le_max_right _ _).trans hHeight)
    have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
    cases upper <;> simp <;> omega
  have hFinalWidth (j : Fin 3) (hj : j ≠ 0) :
      (projectedOutletWindowWidth M a K lateGap : ℤ) ≤ (cell 3).upper j - (cell 3).lower j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    change _ ≤ (capEscapeLeadTail q z height wide lead upper).upper k.succ -
      (capEscapeLeadTail q z height wide lead upper).lower k.succ
    have he := (capEscapeLeadTail_endpoints q z height wide lead upper).2.2 k
    rw [he.1, he.2, add_sub_cancel_left]
    exact Int.ofNat_le.mpr ((le_max_right _ _).trans hWide)
  obtain ⟨hAway, hCapFar, hBodyFar⟩ :=
    capEscapeLead_separation C q cut z height wide lead capHeight outputHeight upper lowerWall hDir
  obtain ⟨X, hX, hAxis, hRef, hHX, hFrame, hPositive, hCharge⟩ :=
    relay buffer lateGap outputHeight hBuffer hGap hOut C C cut capHeight upper hSelf hCap
      (fun j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hMesh j))
      cell hColEq hCells hPair h01 h12 h23 hAway hCapFar hBodyFar hFinalDepth hFinalWidth
  have hZero : finiteRegionCharge P body = 0 := hP.phaseAlignedBoxUnion_charge_zero_three M hM
    Finset.univ cell 0 cut (fun v _ => capEscapeLeadCell_normal_phases C q cut z height wide lead M upper lowerWall hPhase hPeriod hLead v)
  refine ⟨hZero, X, hX, hAxis, hRef, hHX, hFrame, hPositive, ?_⟩
  rw [finiteRegionCharge_union _ _ _ hAway.symm, hZero, add_zero] at hCharge
  exact hCharge

end ContinuousRectangleTilings
