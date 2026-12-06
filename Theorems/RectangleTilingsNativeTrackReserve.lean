import Theorems.RectangleTilingsNativeFarReceiverPeriodic

/-! Reserve an actual chart and its far receiver in one physical guard. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- The local chart's far planes can be rounded to one mesh while
preserving a specified far receiver band inside the physical guard.
On an attached near face the original ambient plane is kept. -/
theorem exists_openCornerReceiverReservation
    (a : Site 3) (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (mesh fat travel height : ℕ) (hMesh : 0 < mesh) (hFat : 0 < fat)
    (hNear : ∀ j, openCornerAmbientLo a s G j = 0 ∨
      openCornerAmbientLo a s G j ≤ -(fat : ℤ) - (mesh : ℤ))
    (hFar : ∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (height : ℤ) else 0) ≤ openCornerAmbientHi a s G j) :
    ∃ lo hi : Site 3,
      let A := openCornerBox a s lo hi
      let B := nativeFarReceiver A (s 2) height
      A.IsNestedIn G ∧ B.IsNestedIn G ∧
      (∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) ≤ hi j ∧
        hi j < (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ)) ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) := by
  let L' (j : Fin 3) := L j + travel
  have hReach (j : Fin 3) : (openCornerReach f L' j : ℤ) =
      (openCornerReach f L j : ℤ) + (travel : ℤ) := by
    fin_cases j <;> simp [L', openCornerReach, Nat.cast_add, add_comm, add_left_comm]
  have hRoom (j : Fin 3) : (openCornerReach f L' j : ℤ) + (fat : ℤ) + (mesh : ℤ) ≤
      openCornerAmbientHi a s G j := by
    have h := hFar j
    have hn : (0 : ℤ) ≤ (if j = 2 then (height : ℤ) else 0) := by split <;> simp
    rw [hReach]
    omega
  obtain ⟨lo, hi, hSub, hLo, _, hHi, hAlignHi, hAlignLo⟩ :=
    exists_alignedOpenCornerEnclosure a s G f L' mesh fat hMesh hNear hRoom
  let A := openCornerBox a s lo hi
  have hOpen (j : Fin 3) : lo j < hi j := by
    have h₁ := hLo j
    have h₂ := (hHi j).1
    have h₃ : (0 : ℤ) ≤ openCornerReach f L' j := Int.natCast_nonneg _
    omega
  have hApos (j : Fin 3) : A.lower j < A.upper j := by
    rw [← sub_pos]
    simpa [A, openCornerBox_width] using sub_pos.mpr (hOpen j)
  have hA : A.IsNestedIn G := by
    intro j
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hApos hSub j
    exact ⟨hl, (hApos j).le, hu⟩
  have hReserve : if s 2 then (height : ℤ) ≤ A.lower 2 - G.lower 2
      else (height : ℤ) ≤ G.upper 2 - A.upper 2 := by
    have h₁ := (hHi 2).2
    have h₂ := hFar 2
    rw [hReach] at h₁
    cases hs : s 2 <;>
      simp [A, openCornerBox, openCornerAmbientHi, hs] at h₂ ⊢ <;> omega
  refine ⟨lo, hi, hA, nativeFarReceiver_nested_in_reservedBand A G (s 2) height hA hReserve,
    hLo, ?_, hAlignHi, hAlignLo⟩
  intro j
  simpa only [hReach] using hHi j

/-- Reserve and fill one actual mixed native patch from its given
physical guard. Rounding leaves enough room for the receiver and
retains literal attachments. Only the guard depth depends on the
track lengths subsequently chosen for global label avoidance. -/
theorem TwoAxisCondition.exists_reservedNativeTrackExterior_withFloors
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 → ∃ K : ℕ,
      ∀ gapFloor : ℕ, ∃ gap cellFat fat : ℕ, gapFloor ≤ gap ∧ 0 < fat ∧
      ∀ heightFloor : ℕ, ∃ height : ℕ, fat ≤ height ∧ heightFloor ≤ height ∧ (M : ℕ) ∣ height ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] (banned : Fin 3 → Finset ℤ)
        (T pad minSpan turnMargin extra : ℕ) (mode : OpenCornerExteriorMode)
        (F G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
        (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t)),
      Fintype.card I ≤ 2 → fat ≤ T → fat ≤ pad → 0 < minSpan →
      (∀ j, fat ≤ f j) → (∀ j, f j + fat ≤ L j) →
      (∀ t, mode.hasExit (axis t)) → Function.Injective axis →
      (∀ t, fat ≤ (X t).native.span) →
      (∀ t, let j := openCornerTurnAxis (axis t)
        cut t = (openCornerReach f L j : ℤ) + fat) →
      (∀ t, (X t).turn + 3 * T ≤ extra) →
      (∀ j, let anchor := openCornerAnchor F s
        openCornerAmbientLo anchor s G j = 0 ∨
        openCornerAmbientLo anchor s G j ≤ -(fat : ℤ) - (M : ℕ)) →
      (∀ j, (openCornerReach f L j : ℤ) + (extra : ℤ) + 2 * (fat : ℤ) + (M : ℕ) +
        (if j = 2 then (height : ℤ) else 0) ≤ openCornerAmbientHi (openCornerAnchor F s) s G j) →
      ∃ lo hi : Site 3,
        let A := openCornerBox (openCornerAnchor F s) s lo hi
        let B := nativeFarReceiver A (s 2) height
        let U := cohortCommonExterior A Finset.univ
          (nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far))
        A.IsNestedIn G ∧ B.IsNestedIn G ∧ finiteRegionCharge P B.finsetCells = 0 ∧
        (∀ j, ((M : ℕ) : ℤ) ∣ physicalChartCut (openCornerAnchor F s) s j (hi j)) ∧
        (∀ j, (extra : ℤ) ≤ A.upper j - A.lower j) ∧
        ∃ (C : ExteriorFatChart cellFat U) (v : Fin C.count)
          (W : OrientedFatFaceFrame (C.withReceiver B) (a * M + gap) none (some v))
          (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl)
            (finiteRegionCharge P U) gap),
          C.count ≤ (24 * 24) ^ 3 ∧ W.frame.axis = 2 ∧
          W.frame.level = (if s 2 then A.lower 2 else A.upper 2) ∧
          FiniteRegionTiling P (U \ packet.region) ∧ FiniteRegionTiling P packet.region ∧
          finiteRegionCharge P (B.finsetCells ∩ packet.region) = -finiteRegionCharge P U := by
  obtain ⟨D, hD, solve⟩ := hP.exists_positiveNativeTrackExterior_withFloors
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM
  obtain ⟨K, solve⟩ := solve a ha haM
  refine ⟨K, fun gapFloor => ?_⟩
  obtain ⟨gap, cellFat, fat, hGap, hFat, solve⟩ := solve gapFloor
  refine ⟨gap, cellFat, fat, hGap, hFat, fun heightFloor => ?_⟩
  let height := (M : ℕ) * (fat + heightFloor + 1)
  have hM' : 1 ≤ (M : ℕ) := M.pos
  have hLen : fat + heightFloor + 1 ≤ height := by
    simpa only [height, one_mul] using Nat.mul_le_mul_right (fat + heightFloor + 1) hM'
  have hH : fat ≤ height := by omega
  have hFloor : heightFloor ≤ height := by omega
  have hDiv : (M : ℕ) ∣ height := dvd_mul_right _ _
  refine ⟨height, hH, hFloor, hDiv, ?_⟩
  intro I J _ _ banned T pad minSpan turnMargin extra mode F G f L s axis cut X
    hCount hT hPad hMin hf hL hAxis hInj hSpan hTurnStart hTurnBudget hNear hFar
  let anchor := openCornerAnchor F s
  let travel := extra + fat
  have hg (j : Fin 3) : (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (M : ℕ) +
      (if j = 2 then (height : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j := by
    have h := hFar j
    dsimp only [travel, anchor]
    push_cast
    omega
  obtain ⟨lo, hi, hAnested, hBnested, hLo, hHi, hAligned, _⟩ :=
    exists_openCornerReceiverReservation anchor s G f L M fat travel height M.pos hFat hNear hg
  let A := openCornerBox anchor s lo hi
  let B := nativeFarReceiver A (s 2) height
  have hZero : finiteRegionCharge P B.finsetCells = 0 :=
    hP.nativeFarReceiver_charge_zero M height hM hDiv A (fun j => (hAnested j).2.1) (s 2)
  have hAwidth (j : Fin 3) : (extra : ℤ) ≤ A.upper j - A.lower j := by
    rw [show A.upper j - A.lower j = hi j - lo j by simp [A, openCornerBox_width]]
    have hLo' := hLo j
    have hHi' := (hHi j).1
    have hr : (0 : ℤ) ≤ openCornerReach f L j := Int.natCast_nonneg _
    dsimp only [travel] at hHi'
    omega
  have hfHi (j : Fin 3) : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j := by
    have h := (hHi j).1
    omega
  have hSpanFit (t : I) : (openCornerReach f L (axis t) : ℤ) +
      (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t) := by
    have h := (hHi (axis t)).1
    have hs : ((X t).native.span : ℤ) + 3 * (T : ℤ) ≤ extra := by exact_mod_cast (X t).native.span_max
    dsimp only [travel] at h
    omega
  have hTurnLo (t : I) : let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn := by
    dsimp only
    have hc := hTurnStart t
    have he : (0 : ℤ) ≤ (X t).turn := Int.natCast_nonneg _
    omega
  have hTurnHi (t : I) : let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j := by
    dsimp only
    have hc := hTurnStart t
    have h := (hHi (openCornerTurnAxis (axis t))).1
    have ht : ((X t).turn : ℤ) + 3 * (T : ℤ) ≤ extra := by exact_mod_cast hTurnBudget t
    dsimp only [travel] at h
    omega
  exact ⟨lo, hi, hAnested, hBnested, hZero, hAligned, hAwidth,
    solve banned T pad minSpan turnMargin extra mode F f L s axis cut X lo hi height
      hCount hT hPad hMin hH hLo hf hL hfHi hAxis hInj hSpan hSpanFit hTurnLo hTurnHi⟩

/-- Default-scale reservation for an actual native track exterior. -/
theorem TwoAxisCondition.exists_reservedNativeTrackExterior
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ a K gap cellFat fat height : ℕ, 0 < fat ∧ fat ≤ height ∧ (M : ℕ) ∣ height ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] (banned : Fin 3 → Finset ℤ)
        (T pad minSpan turnMargin extra : ℕ) (mode : OpenCornerExteriorMode)
        (F G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
        (axis : I → Fin 3) (cut : I → ℤ)
        (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t)),
      Fintype.card I ≤ 2 → fat ≤ T → fat ≤ pad → 0 < minSpan →
      (∀ j, fat ≤ f j) → (∀ j, f j + fat ≤ L j) →
      (∀ t, mode.hasExit (axis t)) → Function.Injective axis →
      (∀ t, fat ≤ (X t).native.span) →
      (∀ t, let j := openCornerTurnAxis (axis t)
        cut t = (openCornerReach f L j : ℤ) + fat) →
      (∀ t, (X t).turn + 3 * T ≤ extra) →
      (∀ j, let anchor := openCornerAnchor F s
        openCornerAmbientLo anchor s G j = 0 ∨
        openCornerAmbientLo anchor s G j ≤ -(fat : ℤ) - (M : ℕ)) →
      (∀ j, (openCornerReach f L j : ℤ) + (extra : ℤ) + 2 * (fat : ℤ) + (M : ℕ) +
        (if j = 2 then (height : ℤ) else 0) ≤ openCornerAmbientHi (openCornerAnchor F s) s G j) →
      ∃ lo hi : Site 3,
        let A := openCornerBox (openCornerAnchor F s) s lo hi
        let B := nativeFarReceiver A (s 2) height
        let U := cohortCommonExterior A Finset.univ
          (nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far))
        A.IsNestedIn G ∧ B.IsNestedIn G ∧ finiteRegionCharge P B.finsetCells = 0 ∧
        (∀ j, ((M : ℕ) : ℤ) ∣ physicalChartCut (openCornerAnchor F s) s j (hi j)) ∧
        (∀ j, (extra : ℤ) ≤ A.upper j - A.lower j) ∧
        ∃ (C : ExteriorFatChart cellFat U) (v : Fin C.count)
          (W : OrientedFatFaceFrame (C.withReceiver B) (a * M + gap) none (some v))
          (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl)
            (finiteRegionCharge P U) gap),
          C.count ≤ (24 * 24) ^ 3 ∧ W.frame.axis = 2 ∧
          W.frame.level = (if s 2 then A.lower 2 else A.upper 2) ∧
          FiniteRegionTiling P (U \ packet.region) ∧ FiniteRegionTiling P packet.region ∧
          finiteRegionCharge P (B.finsetCells ∩ packet.region) = -finiteRegionCharge P U := by
  obtain ⟨D, hD, solve⟩ := hP.exists_reservedNativeTrackExterior_withFloors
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
  obtain ⟨height, hf, _, hd, fill⟩ := fill 0
  exact ⟨a, K, gap, cellFat, fat, height, hFat, hf, hd, fill⟩
end ContinuousRectangleTilings
