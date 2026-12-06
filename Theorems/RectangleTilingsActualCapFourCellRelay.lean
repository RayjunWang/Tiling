import Theorems.RectangleTilingsCapFourCellRelayChart

/-! An actual early phase cap followed by the four literal relay cells. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positiveInsetCapFourCellRelay_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth faceWidth oldHeight fat clear : ℕ,
      0 < depth ∧ 0 < faceWidth ∧ 0 < oldHeight ∧ 0 < fat ∧ 0 < clear ∧ (M : ℕ) ∣ oldHeight ∧
    ∀ buffer lateGap outputHeight : ℕ,
      clear ≤ buffer → clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    ∀ (C F : HalfOpenLatticeBox 2) (cut : ℤ) (capHeight : ℕ) (upper : Bool),
      F.IsNestedIn C → depth ≤ capHeight → (∀ j, (faceWidth : ℤ) ≤ F.upper j - F.lower j) →
    ∀ cell : Fin 4 → HalfOpenLatticeBox 3,
    let cap := inwardCapPrism cut capHeight (!upper) C
    let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
    let tail := cell 3
    cell 0 = inwardCapPrism cut (oldHeight + buffer) upper F →
    (∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    FatRectangularFaceAdjacent fat (cell 0) (cell 1) →
    FatRectangularFaceAdjacent fat (cell 1) (cell 2) →
    FatRectangularFaceAdjacent fat (cell 2) (cell 3) →
    Disjoint body cap.finsetCells →
    Disjoint cap.finsetCells (tail.farLayerBox 0 upper outputHeight).finsetCells →
    Disjoint body (tail.farLayerBox 0 upper outputHeight).finsetCells →
    ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ tail.upper 0 - tail.lower 0 →
    (∀ j ≠ (0 : Fin 3), (projectedOutletWindowWidth M a K lateGap : ℤ) ≤ tail.upper j - tail.lower j) →
    ∃ X : ExteriorReceiver P M a K lateGap tail,
      X.source = tail ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
      (∀ j : Fin 2, tail.lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ tail.upper j.succ) ∧
      FiniteRegionTiling P ((cap.finsetCells ∪ body) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P (cap.finsetCells ∪ body) := by
  obtain ⟨Dp, hDp, packet⟩ := hP.exists_insetPhaseCapPackets_three
  obtain ⟨Dr, _, relay⟩ := hP.exists_relayActualCapOutlet_three
  refine ⟨max Dp Dr, hDp.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD
  obtain ⟨mp, hmp, packet⟩ := packet M hM ((le_max_left _ _).trans hD)
  obtain ⟨mr, _, relay⟩ := relay M hM ((le_max_right _ _).trans hD)
  refine ⟨max mp mr, hmp.trans_le (le_max_left _ _), ?_⟩
  intro a ha haM
  have hp : mp ≤ a := (le_max_left _ _).trans ha
  obtain ⟨oldK, oldFat, oldClear, hOldFat, _, packet⟩ := packet a hp haM
  obtain ⟨K, fat, clear, hFat, hClear, relay⟩ := relay a ((le_max_right _ _).trans ha) haM oldK
  let oldGap := max oldClear clear
  let oldDepth := a * (M : ℕ) + oldGap
  let oldHeight := oldDepth * (M : ℕ)
  let depth := max oldFat oldDepth
  let faceWidth := max oldFat (projectedOutletWindowWidth M a oldK oldGap)
  have hOldDepth : 0 < oldDepth := (Nat.mul_pos (hmp.trans_le hp) M.pos).trans_le (Nat.le_add_right _ _)
  have hOldHeight : oldDepth ≤ oldHeight := Nat.le_mul_of_pos_right _ M.pos
  refine ⟨K, depth, faceWidth, oldHeight, fat, clear, hOldDepth.trans_le (le_max_right _ _),
    hOldFat.trans_le (le_max_left _ _), hOldDepth.trans_le hOldHeight, hFat, hClear, dvd_mul_left _ _, ?_⟩
  intro buffer lateGap outputHeight hBuffer hLate hH C F cut capHeight upper hFC hCap hFW cell cap body tail
    hColumn hWidth hPair h01 h12 h23 hAway hCapFar hBodyFar hLateDepth hLateWidth
  let start := if upper then cut else cut - (capHeight : ℤ)
  have hStart : tailPrismBox start capHeight C = cap := by cases upper <;> rfl
  have hInput : ∃ oldX : ExteriorReceiver P M a oldK oldGap cap,
      oldX.axis = 0 ∧ oldX.reflected = upper ∧ oldX.height = oldHeight ∧
      (∀ j : Fin 2, F.lower j ≤ oldX.frame.frame.box.lower j.succ ∧ oldX.frame.frame.box.upper j.succ ≤ F.upper j) ∧
      FiniteRegionTiling P (cap.finsetCells ∪ oldX.output) := by
    rw [← hStart]
    obtain ⟨X, _, hAxis, hRef, hHeight, _, hFrame, hTile, _⟩ :=
      packet oldGap oldHeight (le_max_left _ _) hOldHeight C F start capHeight upper hFC hCap hFW
    exact ⟨X, hAxis, hRef, hHeight, hFrame, hTile⟩
  obtain ⟨oldX, hAxis, hRef, hOldX, hFrame, hTile⟩ := hInput
  have hPast : tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F =
      inwardCapPrism cut oldHeight upper F := by
    cases upper <;> simp [hRef, ExteriorReceiver.sourceCollarStart, cap, inwardCapPrism, tailPrismBox]
  have hColEq : (cell 0) = fixedReceiverBuffer
      (tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F) 0 upper buffer := by
    rw [hPast, inwardCapPrism_buffer, hColumn]
  have hPos (j : Fin 3) : cap.lower j < cap.upper j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · have h : (0 : ℤ) < capHeight := Int.natCast_pos.mpr (hOldDepth.trans_le ((le_max_right _ _).trans hCap))
      cases upper <;> simp [cap, inwardCapPrism, tailPrismBox] <;> omega
    · change C.lower k < C.upper k
      have h := hFC k
      have hw := hFW k
      have hf : (0 : ℤ) < faceWidth := Int.natCast_pos.mpr (hOldFat.trans_le (le_max_left _ _))
      omega
  have hLateral (j : Fin 3) (hj : j ≠ 0) :
      cap.lower j ≤ (cell 0).lower j ∧ (cell 0).upper j ≤ cap.upper j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    rw [hColumn]
    exact ⟨(hFC k).1, (hFC k).2.2⟩
  have hCapFace : if upper then (cell 0).upper 0 = cap.lower 0 else (cell 0).lower 0 = cap.upper 0 := by
    rw [hColumn]
    cases upper <;> simp [cap, inwardCapPrism, tailPrismBox]
  let A := capFourCellRelayChart fat cell hWidth hPair h01 h12 h23
  have hClosed := capFourCellRelayChart_closedFace fat hFat cell hWidth hPair h01 h12 h23 cap upper
    hPos hAway hLateral hCapFace
  exact relay oldGap lateGap outputHeight (le_max_right _ _) hLate hH oldX F oldHeight buffer upper
    hAxis hRef (hOldX ▸ hOldHeight) hOldX.le hBuffer hFrame A (0 : Fin 4) (3 : Fin 4) le_rfl
    (by change (0 : Fin 4) ≠ 3; decide) hColEq hClosed hAway.symm hCapFar hBodyFar hLateDepth hLateWidth hTile

end ContinuousRectangleTilings
