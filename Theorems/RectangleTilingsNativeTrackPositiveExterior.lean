import Theorems.RectangleTilingsNativeTrackCuts

/-! Positive exterior of an actual native patch and its far receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

/-- A regular receiver reaches away from the actual far face of an
exceptional chart and has its complete tangential support. -/
def nativeFarReceiver (A : HalfOpenLatticeBox 3) (reverse : Bool) (height : ℕ) :
    HalfOpenLatticeBox 3 :=
  A.axisSlab 2 (if reverse then A.lower 2 - (height : ℤ) else A.upper 2)
    (if reverse then A.lower 2 else A.upper 2 + (height : ℤ))

theorem nativeFarReceiver_disjoint (A : HalfOpenLatticeBox 3) (reverse : Bool) (height : ℕ) :
    Disjoint A.finsetCells (nativeFarReceiver A reverse height).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hA := (A.mem_finsetCells_iff x).mp hx 2
  have hB := ((nativeFarReceiver A reverse height).mem_finsetCells_iff x).mp hy 2
  cases reverse <;> simp [nativeFarReceiver, HalfOpenLatticeBox.axisSlab] at hB <;> omega

private theorem nativeFarReceiver_width (A : HalfOpenLatticeBox 3) (reverse : Bool) (height : ℕ)
    (j : Fin 3) :
    (nativeFarReceiver A reverse height).upper j - (nativeFarReceiver A reverse height).lower j =
      if j = 2 then (height : ℤ) else A.upper j - A.lower j := by
  by_cases hj : j = 2
  · subst j
    cases reverse <;> simp [nativeFarReceiver, HalfOpenLatticeBox.axisSlab]
  · simp [nativeFarReceiver, HalfOpenLatticeBox.axisSlab, hj]

private theorem nativeFarReceiver_face_contact
    {fat : ℕ} {U : Finset (Site 3)} (C : ExteriorFatChart fat U)
    (A : HalfOpenLatticeBox 3) (reverse : Bool) (height : ℕ) (hg : 0 < fat)
    (hNested : U ⊆ A.finsetCells)
    (hFree : ∀ x ∈ A.finsetCells, (if reverse then x 2 = A.lower 2 else x 2 + 1 = A.upper 2) → x ∈ U) :
    ∃ v, FatRectangularFaceAdjacent fat (nativeFarReceiver A reverse height) (C.cell v) := by
  let B := nativeFarReceiver A reverse height
  have hR (j : Fin 3) : (C.cell C.root).lower j < (C.cell C.root).upper j := by
    have h := C.width C.root j
    omega
  have hIn : (C.cell C.root).finsetCells ⊆ A.finsetCells := (C.cell_subset C.root).trans hNested
  have hA (j : Fin 3) : A.lower j < A.upper j := by
    obtain ⟨h₁, h₂⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hR hIn j
    have h := hR j
    omega
  have hB (j : Fin 3) (hj : j ≠ 2) :
      B.lower j = A.lower j ∧ B.upper j = A.upper j := by
    simp [B, nativeFarReceiver, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hTang (j : Fin 3) (hj : j ≠ 2) : B.lower j ≤ A.lower j ∧ A.upper j ≤ B.upper j :=
    ⟨(hB j hj).1.le, (hB j hj).2.ge⟩
  cases reverse
  · let x : Site 3 := fun j => A.upper j - 1
    have hx : x ∈ A.finsetCells := (A.mem_finsetCells_iff x).mpr (fun j => by
      have h := hA j
      dsimp [x]
      omega)
    have hx' : x 2 + 1 = A.upper 2 := by simp [x]
    exact C.face_of_full_upper_interface A B 2 (Int.ofNat_lt.mpr hg) hNested
      (by simp [B, nativeFarReceiver, HalfOpenLatticeBox.axisSlab]) hTang x (hFree x hx hx') hx'
  · have hx : A.lower ∈ A.finsetCells := (A.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hA j⟩)
    exact C.face_of_full_lower_interface A B 2 (Int.ofNat_lt.mpr hg) hNested
      (by simp [B, nativeFarReceiver, HalfOpenLatticeBox.axisSlab]) hTang A.lower (hFree _ hx rfl) rfl

/-- An ordered incoming frame at an actual far receiver uses the
literal z face. This retains the normal and the level even when its
output charge is zero and the positive packet has no boxes. -/
theorem nativeFarReceiver_frame_normal
    {g : ℤ} {U : Finset (Site 3)} (C : ExteriorFatChart g U)
    (A : HalfOpenLatticeBox 3) (reverse : Bool) (height depth : ℕ)
    (hg : 0 < g) (hDepth : 0 < depth) (hSub : U ⊆ A.finsetCells) (v : Fin C.count)
    (W : OrientedFatFaceFrame (C.withReceiver (nativeFarReceiver A reverse height)) depth none (some v))
    (hOrdered : ∀ j ≠ W.frame.axis, W.frame.box.lower j ≤ W.frame.box.upper j) :
    W.frame.axis = 2 ∧ W.frame.level = if reverse then A.lower 2 else A.upper 2 := by
  let B := nativeFarReceiver A reverse height
  have hP (j : Fin 3) : (C.cell v).lower j < (C.cell v).upper j := by
    have h := C.width v j
    omega
  obtain ⟨hLower, hUpper⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hP
    ((C.cell_subset v).trans hSub) 2
  have hb₀ : B.lower 2 = if reverse then A.lower 2 - (height : ℤ) else A.upper 2 := by
    simp [B, nativeFarReceiver, HalfOpenLatticeBox.axisSlab]
  have hb₁ : B.upper 2 = if reverse then A.lower 2 else A.upper 2 + (height : ℤ) := by
    simp [B, nativeFarReceiver, HalfOpenLatticeBox.axisSlab]
  have hd : (0 : ℤ) < depth := Int.ofNat_lt.mpr hDepth
  have hAx : W.frame.axis = 2 := by
    by_contra h
    have hn : (2 : Fin 3) ≠ W.frame.axis := Ne.symm h
    have hi := W.frame.inset 2 hn
    have hs := hOrdered 2 hn
    rcases W.incident with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
      simp only [hlo, hhi, ExteriorFatChart.withReceiver] at hi <;>
      cases reverse <;> simp [B] at hb₀ hb₁ <;> omega
  refine ⟨hAx, ?_⟩
  have hLow := W.frame.lowerFace
  have hUp := W.frame.upperFace
  rw [hAx] at hLow hUp
  have hw := hP 2
  have hLen : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  rcases W.incident with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
    simp only [hl, hu, ExteriorFatChart.withReceiver] at hLow hUp <;>
    cases reverse <;> simp [B] at hb₀ hb₁ ⊢ <;> omega

/-- Fill the literal projected outside of an exceptional arena and
construct its positive outlet into an actual far receiver. The width
is chosen from a fixed two-track chart bound before any global count. -/
theorem TwoAxisCondition.exists_positiveNativeTrackExterior_withFloors {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 → ∃ K : ℕ,
      ∀ gapFloor : ℕ, ∃ gap cellFat fat : ℕ, gapFloor ≤ gap ∧ 0 < fat ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] (banned : Fin 3 → Finset ℤ)
        (T pad minSpan turnMargin extra : ℕ) (mode : OpenCornerExteriorMode)
        (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
        (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
        (lo hi : Site 3) (receiverHeight : ℕ),
      Fintype.card I ≤ 2 → fat ≤ T → fat ≤ pad → 0 < minSpan → fat ≤ receiverHeight →
      (∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) →
      (∀ j, fat ≤ f j) → (∀ j, f j + fat ≤ L j) →
      (∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j) →
      (∀ t, mode.hasExit (axis t)) → Function.Injective axis →
      (∀ t, fat ≤ (X t).native.span) →
      (∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t)) →
      (∀ t, let j := openCornerTurnAxis (axis t)
        (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn) →
      (∀ t, let j := openCornerTurnAxis (axis t)
        cut t + (X t).turn + 3 * (T : ℤ) + (fat : ℤ) ≤ hi j) →
      let E := fun t => (X t).native
      let far := fun t => (X t).far
      let A := openCornerBox (openCornerAnchor F s) s lo hi
      let B := nativeFarReceiver A (s 2) receiverHeight
      let U := cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far)
      ∃ (C : ExteriorFatChart cellFat U) (v : Fin C.count)
        (W : OrientedFatFaceFrame (C.withReceiver B) (a * M + gap) none (some v))
        (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) (finiteRegionCharge P U) gap),
        C.count ≤ (24 * 24) ^ 3 ∧ W.frame.axis = 2 ∧
        W.frame.level = (if s 2 then A.lower 2 else A.upper 2) ∧
        FiniteRegionTiling P (U \ packet.region) ∧ FiniteRegionTiling P packet.region ∧
        finiteRegionCharge P (B.finsetCells ∩ packet.region) = -finiteRegionCharge P U := by
  obtain ⟨D, hD, fill⟩ := hP.exists_filledFatChart_chargeOutlet_withFloors
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hScaleMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hScaleMin, ?_⟩
  intro a hMinimum haM
  obtain ⟨K, fill⟩ := fill a hMinimum haM ((24 * 24) ^ 3)
  refine ⟨K, fun gapFloor => ?_⟩
  obtain ⟨gap, cellFat, hGap, hCell, fill⟩ := fill gapFloor
  let depth := a * M + gap
  let span := 2 * gap + K * (a * M + M + gap)
  let fat := cellFat + 2 * depth + span + 1
  have hg : 0 < fat := by dsimp [fat]; omega
  have hc : (cellFat : ℤ) ≤ fat := by dsimp [fat]; omega
  have hDepth : (depth : ℤ) ≤ fat := by dsimp [fat]; omega
  have hs : (span : ℤ) ≤ (fat : ℤ) - 2 * (depth : ℤ) := by
    dsimp only [fat]
    push_cast
    omega
  refine ⟨gap, cellFat, fat, hGap, hg, ?_⟩
  intro I J _ _ banned T pad minSpan turnMargin extra mode F f L s axis cut X lo hi receiverHeight
    hCount hT hPad hMin hReceiver hlo hf hL hHi hAxis hInjective hSpan hSpanFit hTurnLo hTurnHi
    E far A B U
  have hTpos := hg.trans_le hT
  have hAxis' (t : I) : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical (hAxis t)
  have hL' := fun j => (Nat.le_add_right _ _).trans (hL j)
  have hLo' (j : Fin 3) : lo j ≤ 0 := by have h := hlo j; omega
  have hHi' (j : Fin 3) : (openCornerReach f L j : ℤ) + 1 ≤ hi j := by have h := hHi j; omega
  have hInside (t : I) := (X t).detourEnvelope_budget lo hi fat hg hPad hLo' hL' hHi
    (hSpan t) (hSpanFit t) (hTurnLo t) (hTurnHi t)
  have hVertical : Pairwise (fun t u : I =>
      (placedGridRoom T (E t).site).upper 2 + 2 ≤ (placedGridRoom T (E u).site).lower 2 ∨
      (placedGridRoom T (E u).site).upper 2 + 2 ≤ (placedGridRoom T (E t).site).lower 2) := by
    have hPad' : 2 ≤ pad := by dsimp [fat] at hPad; omega
    have kind (j : Fin 3) (hj : j ≠ 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    intro t u htu
    rcases kind (axis t) (hAxis' t) with ht | ht <;>
      rcases kind (axis u) (hAxis' u) with hu | hu
    · exact False.elim (htu (hInjective (ht.trans hu.symm)))
    · exact fixedApertureBentExit_vertical_separated (X t) (X u) ht hu hPad'
    · exact (fixedApertureBentExit_vertical_separated (X u) (X t) hu ht hPad').symm
    · exact False.elim (htu (hInjective (ht.trans hu.symm)))
  have make (t : I) := (E t).exists_bentTrack_detourEnvelope (far t) (openCornerTurnAxis (axis t))
    (openCornerTurnAxis_ne_vertical _).symm (hAxis' t).symm (openCornerTurnAxis_ne _)
    (X t).same hTpos
  choose envelope hPos hFace hLowEq hHighEq hObs hLower hUpper hNest using make
  have hLow (t : I) : (envelope t).lower 2 < (placedGridRoom T (E t).site).lower 2 := by rw [hLowEq]; omega
  have hHigh (t : I) : (placedGridRoom T (E t).site).upper 2 < (envelope t).upper 2 := by rw [hHighEq]; omega
  have hSep : Pairwise (fun t u => Disjoint (envelope t).cells (envelope u).cells) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    intro x ht hu
    have h₁ := ht 2
    have h₂ := hu 2
    rw [hLowEq, hHighEq] at h₁ h₂
    rcases hVertical htu with h | h <;> omega
  have hConn := localOpenCorner_bentTrackExterior_connected mode F s f L T minSpan extra lo hi hTpos hMin
    hL' (fun j => hg.trans_le (hf j)) hLo' hHi' axis hAxis E far (fun t => (X t).same)
    envelope hPos hFace hLow hHigh hSep
    (fun t => hNest t A ((hInside t).2 _ (Or.inl rfl)) ((hInside t).2 _ (Or.inr rfl))
      (hInside t).1.1 (hInside t).1.2) hObs hLower hUpper
  have hGap := bentTrackChartLevels_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    lo hi fat hTpos hT hPad hlo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
  obtain ⟨C, hN⟩ := exists_nativeBentTrack_fatChart mode F f L s axis E far lo hi fat
    hCount hAxis' (fun t => (X t).same) hL' hLo' hHi' hGap hConn
  have hU : U ⊆ A.finsetCells := Finset.sdiff_subset
  have hLast : (L 2 : ℤ) + 1 ≤ hi 2 := by simpa [openCornerReach] using hHi' 2
  have hFree := nativeBentChart_farLayer mode F f L s axis E far lo hi hL' hAxis' (fun t => (X t).same) hLast
  obtain ⟨v, hv⟩ := nativeFarReceiver_face_contact C A (s 2) receiverHeight hg hU hFree
  have hD : Disjoint U B.finsetCells := (nativeFarReceiver_disjoint A (s 2) receiverHeight).mono_left hU
  have hAwidth (j : Fin 3) : (fat : ℤ) ≤ A.upper j - A.lower j := by
    have hp (i : Fin 3) : (C.cell v).lower i < (C.cell v).upper i := by have := C.width v i; omega
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hp ((C.cell_subset v).trans hU) j
    have h := C.width v j
    omega
  have hBwidth (j : Fin 3) : (fat : ℤ) ≤ B.upper j - B.lower j := by
    change (fat : ℤ) ≤ (nativeFarReceiver A (s 2) receiverHeight).upper j -
      (nativeFarReceiver A (s 2) receiverHeight).lower j
    rw [nativeFarReceiver_width]
    split
    · exact Int.ofNat_le.mpr hReceiver
    · exact hAwidth j
  let Y := C.weakenFat hc
  have hF : FatRectangularFaceAdjacent fat (Y.withReceiver B none) (Y.withReceiver B (some v)) := hv
  obtain ⟨W, hW⟩ := exists_orientedFatFaceFrame_of_contact (Y.withReceiver B) depth fat hF
    (fun j => ⟨hDepth.trans (hBwidth j), hDepth.trans (C.width v j)⟩)
  have hWfit (j : Fin 3) (hj : j ≠ W.frame.axis) :
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j := by
    simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hs.trans (hW j hj)
  have hDepthPos : 0 < depth := by
    have ha : 0 < a := hScaleMin.trans_le hMinimum
    exact (Nat.mul_pos ha M.pos).trans_le (Nat.le_add_right _ _)
  obtain ⟨hAxis, hLevel⟩ := nativeFarReceiver_frame_normal Y A (s 2) receiverHeight depth
    (by exact_mod_cast hCell) hDepthPos hU v W (fun j hj => by
      have h := hWfit j hj
      omega)
  obtain ⟨packet, hLocal, hPacket, hCharge⟩ := fill Y hN B hD
    (fun j => hc.trans (hBwidth j)) v W hWfit
  exact ⟨Y, v, W, packet, hN, hAxis, hLevel, hLocal, hPacket, hCharge⟩

/-- The native exterior with a default phase-one scale and local gap. -/
theorem TwoAxisCondition.exists_positiveNativeTrackExterior {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ a K gap cellFat fat : ℕ, 0 < fat ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] (banned : Fin 3 → Finset ℤ)
        (T pad minSpan turnMargin extra : ℕ) (mode : OpenCornerExteriorMode)
        (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
        (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
        (lo hi : Site 3) (receiverHeight : ℕ),
      Fintype.card I ≤ 2 → fat ≤ T → fat ≤ pad → 0 < minSpan → fat ≤ receiverHeight →
      (∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) →
      (∀ j, fat ≤ f j) → (∀ j, f j + fat ≤ L j) →
      (∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j) →
      (∀ t, mode.hasExit (axis t)) → Function.Injective axis →
      (∀ t, fat ≤ (X t).native.span) →
      (∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t)) →
      (∀ t, let j := openCornerTurnAxis (axis t)
        (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn) →
      (∀ t, let j := openCornerTurnAxis (axis t)
        cut t + (X t).turn + 3 * (T : ℤ) + (fat : ℤ) ≤ hi j) →
      let E := fun t => (X t).native
      let far := fun t => (X t).far
      let A := openCornerBox (openCornerAnchor F s) s lo hi
      let B := nativeFarReceiver A (s 2) receiverHeight
      let U := cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far)
      ∃ (C : ExteriorFatChart cellFat U) (v : Fin C.count)
        (W : OrientedFatFaceFrame (C.withReceiver B) (a * M + gap) none (some v))
        (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) (finiteRegionCharge P U) gap),
        C.count ≤ (24 * 24) ^ 3 ∧ W.frame.axis = 2 ∧
        W.frame.level = (if s 2 then A.lower 2 else A.upper 2) ∧
        FiniteRegionTiling P (U \ packet.region) ∧ FiniteRegionTiling P packet.region ∧
        finiteRegionCharge P (B.finsetCells ∩ packet.region) = -finiteRegionCharge P U := by
  obtain ⟨D, hD, solve⟩ := hP.exists_positiveNativeTrackExterior_withFloors
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, _, fill⟩ := solve M hM hDM
  let a := (minimum + 1) * (M : ℕ) + 1
  have hM' : 1 ≤ (M : ℕ) := M.pos
  have hA : minimum ≤ a := by
    have h := Nat.mul_le_mul_left (minimum + 1) hM'
    simp only [Nat.mul_one] at h
    dsimp [a]
    omega
  have hPhase : Nat.ModEq (M : ℕ) a 1 := by simp [Nat.ModEq, a, Nat.add_mod]
  obtain ⟨K, fill⟩ := fill a hA hPhase
  obtain ⟨gap, cellFat, fat, _, hFat, fill⟩ := fill 0
  exact ⟨a, K, gap, cellFat, fat, hFat, fill⟩
end ContinuousRectangleTilings
