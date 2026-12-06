import Theorems.RectangleTilingsCapCornerReservedBand

/-! A single choice of the phased band protects both the cap relay and
the outgoing physical packet layer from the continuing catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem exists_selectedCapCornerReservedBand {ι : Type} (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3) (own : ι → Fin 3)
    (A : HalfOpenLatticeBox 3) (B C : HalfOpenLatticeBox 2)
    (M period : ℕ+) (mesh rodBound N height wide lead outputHeight earlyGap lateGap margin coreBound fat columnMin : ℕ)
    (cut start finish : ℤ) (upper : Bool)
    (hCount : I.card ≤ N) (hHeight : (M : ℕ) ∣ height) (hLead : (M : ℕ) ∣ lead)
    (hOutputHeight : (M : ℕ) ∣ outputHeight)
    (hOrder : ∀ r ∈ I, (R r).lower 0 ≤ (R r).upper 0)
    (hRod : ∀ r ∈ I, ∀ j ≠ own r, (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hCorner : ∀ j : Fin 2, (C.lower j = A.lower j.succ ∨ C.upper j = A.upper j.succ) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hGuard : ∀ r ∈ I, ∀ j ≠ own r,
      A.lower j + ((3 * mesh + earlyGap : ℕ) : ℤ) ≤ (R r).lower j ∧
        (R r).upper j + ((3 * mesh + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hB : B.IsNestedIn (RodPrivateColumns.transverse A)) (hC : C.IsNestedIn (RodPrivateColumns.transverse A))
    (hBasePhase : ∀ j, B.upper j ≡ B.lower j [ZMOD (period : ℤ)])
    (hWideDiv : (period : ℕ) ∣ wide) (hMarginDiv : (period : ℕ) ∣ margin)
    (hCoreBound : ∀ j, B.lower j - A.lower j.succ ≤ (coreBound : ℤ) ∧
      A.upper j.succ - B.upper j ≤ (coreBound : ℤ))
    (hBRoom : ∀ j, 2 * reach N period rodBound wide lateGap +
      (wide : ℤ) + 2 * (margin : ℤ) ≤ B.upper j - B.lower j)
    (hEarlyLate : earlyGap ≤ lateGap) (hMargin : 3 * mesh + fat ≤ margin)
    (hStartPhase : start ≡ cut [ZMOD (M : ℤ)])
    (hColumn : if upper then finish + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ start) :
    let total := height + lead + outputHeight
    let lowerWall := decide (C.lower 1 = A.lower 2)
    ((((I.card + 1) * ((total + rodBound + 2 * lateGap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start →
    ∃ (band : ℤ) (q : Site 2),
      let z := capEscapeTurnStart band lead outputHeight upper
      let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
      start ≤ band ∧ band + (total : ℤ) ≤ finish ∧ z ≡ cut [ZMOD (M : ℤ)] ∧
      (if upper then z + (height : ℤ) + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ z) ∧
      (if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1) ∧
      (∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j ∧
        q j ≡ B.lower j + (margin : ℤ) [ZMOD (period : ℤ)]) ∧
      (square wide q).IsNestedIn B ∧
      NearSameCapCorner (RodPrivateColumns.transverse A) C (capEscapeEnvelope C q wide)
        (reach N period rodBound wide lateGap + ((coreBound + 3 * mesh + wide + margin : ℕ) : ℤ) +
          3 * (mesh : ℤ) + wide) ∧
      (∀ r ∈ I, (cell 0).SeparatedBy (R r) (earlyGap : ℤ) ∧ (cell 1).SeparatedBy (R r) (earlyGap : ℤ) ∧
        (cell 2).SeparatedBy (R r) (lateGap : ℤ) ∧ (cell 3).SeparatedBy (R r) (lateGap : ℤ) ∧
        ((cell 3).farLayerBox 0 upper outputHeight).SeparatedBy (R r) (lateGap : ℤ)) := by
  intro total lowerWall hRoom
  have hPeriod : (M : ℕ) ∣ total := dvd_add (dvd_add hHeight hLead) hOutputHeight
  obtain ⟨band, q, hBand, hEnd, hPhase, _, hQ, hInside, _, _, hAwayColumn, hAwayWall, hAwayTurn, hAwayWide⟩ :=
    exists_capCornerEscapePlacement I R own A B C M period mesh rodBound N wide total earlyGap lateGap margin coreBound
      start finish hCount hPeriod hOrder hRod hCorner hGuard hB hC hBasePhase hWideDiv hMarginDiv hCoreBound
      hBRoom hRoom hEarlyLate
  let z := capEscapeTurnStart band lead outputHeight upper
  let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  have ho : (0 : ℤ) ≤ outputHeight := Int.natCast_nonneg _
  have hNearTurn : band ≤ z ∧ z + (height : ℤ) ≤ band + (total : ℤ) := by
    cases upper <;> simp [z, capEscapeTurnStart, total, Nat.cast_add] <;> omega
  have hPhaseBase := hPhase.trans hStartPhase
  have hLeadMod : (lead : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hLead)
  have hOutputMod : (outputHeight : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hOutputHeight)
  have hZPhase : z ≡ cut [ZMOD (M : ℤ)] := by
    cases upper
    · exact hPhaseBase
    · simpa [z, capEscapeTurnStart] using (hPhaseBase.add hLeadMod).add hOutputMod
  have hCol : if upper then z + (height : ℤ) + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ z := by
    cases upper <;> simp at hColumn ⊢ <;> omega
  have hDir : if upper then z + (height : ℤ) ≤ cut else cut ≤ z := by
    have hNonneg : (0 : ℤ) ≤ columnMin := Int.natCast_nonneg _
    cases upper <;> simp at hCol ⊢ <;> omega
  have hTurn : if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1 :=
    capEscape_turnGap_of_corner hB hCorner hMargin (fun j => ⟨(hQ j).1, (hQ j).2.1⟩)
  have hTurn0 : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1 := by
    have h : (0 : ℤ) ≤ fat := Int.natCast_nonneg _
    by_cases hLower : C.lower 1 = A.lower 2 <;> simp [lowerWall, hLower] at hTurn ⊢ <;> omega
  refine ⟨band, q, hBand, hEnd, hZPhase, hCol, hTurn,
    fun j => ⟨(hQ j).1, (hQ j).2.1, (hQ j).2.2.1⟩, hInside, ?_, ?_⟩
  · apply capEscapeEnvelope_near _ ?_ hCorner (fun j => (hQ j).2.2.2)
    exact add_nonneg (reach_nonneg N period rodBound wide lateGap period.pos) (Int.natCast_nonneg _)
  · intro r hr
    obtain ⟨colStart, colDepth, hColumnBox⟩ := capEscapeInitialColumn_is_prism C cut z height upper hDir
    have hw := (hAwayWall r hr).mono_endpoints
      (tailPrismBox_endpoint_mono (C := capEscapeWallStrip C (q 0) wide) (D := capEscapeWallStrip C (q 0) wide)
        (fun j => ⟨le_rfl, ((capEscapeEnvelope_components C q wide (fun k => (hC k).2.1)).2.1 j).2.1, le_rfl⟩)
        hNearTurn.1 hNearTurn.2)
    have ht := (hAwayTurn r hr).mono_endpoints
      (tailPrismBox_endpoint_mono (capEscapeTrimmedTurn_nested C q wide lowerWall
        (fun j => (hC j).2.1) hTurn0) hNearTurn.1 hNearTurn.2)
    obtain ⟨hLast, hFar⟩ := capEscapeLeadTail_farLayer_in_band q band height wide lead outputHeight upper
    refine ⟨?_, hw, ht, (hAwayWide r hr).mono_endpoints hLast, (hAwayWide r hr).mono_endpoints hFar⟩
    change (capEscapeInitialColumn C cut z height upper).SeparatedBy (R r) (earlyGap : ℤ)
    rw [hColumnBox]
    exact hAwayColumn r hr colStart colDepth

end ContinuousRectangleTilings

