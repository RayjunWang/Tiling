import Theorems.RectangleTilingsInsetNativePrismProducer
import Theorems.RectangleTilingsWholeFingerNativeCharts
import Theorems.RectangleTilingsNativeCollectorInputs

/-! Produce actual native packets in the inset lateral base of the later
collector, while keeping the full first native box and original hole. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem TwoAxisCondition.exists_selectedInsetNativeOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D₀ ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap outputHeight receiverPad : ℕ, clear ≤ gap → a * M + gap ≤ outputHeight →
      let depth := a * M + gap
      let side := 2 * depth + 2 * gap + K * (a * M + M + gap)
      let outerSide := side + 2 * receiverPad
      ∀ (mesh : ℕ+), fat ≤ (mesh : ℕ) → clear ≤ (mesh : ℕ) → depth ≤ (mesh : ℕ) →
      ∀ {κ ι : Type} [Fintype κ] {ambient : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
        (_G : RawWholeFingerGeometry mesh oldBound capDepth ambient physical room lo hi phase normalPeriod)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {N rodCount escapeGap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
          N rodCount mesh (wholeFingerWidth oldBound mesh capDepth) mesh escapeGap margin length q y level spineY),
      (mesh : ℕ) ≤ escapeGap → (mesh : ℕ) ≤ margin →
      (∀ i, y i + 2 * (mesh : ℤ) ≤ ambient.upper 2) →
      (∀ i j, (minimum : ℤ) ≤ (physical i).upper j - (physical i).lower j ∧
        (physical i).upper j - (physical i).lower j ≤ (oldBound : ℤ)) →
      ∀ (E : κ → HalfOpenLatticeBox 2) (corner : κ → Fin 2 → Bool),
      (∀ i, (hull mesh (nativeRoomBase room i) (q i) (y i)).IsNestedIn (E i) ∧
        (E i).IsNestedIn (RodPrivateColumns.transverse ambient)) →
      (∀ i j, (E i).lower j < q i j ∧ q i j + (mesh : ℤ) < (E i).upper j) →
      (∀ i, (E i).lower 1 ≤ y i ∧ y i + (mesh : ℤ) ≤ (E i).upper 1) →
      (∀ i j, (nativeRoomBase room i).upper j - (nativeRoomBase room i).lower j +
        2 * ((PrivateColumnPlacement.lookupWidth N (N + rodCount) mesh
          (wholeFingerWidth oldBound mesh capDepth) mesh escapeGap : ℤ) + margin +
          SparseDetours.reach N mesh mesh mesh escapeGap) < (E i).upper j - (E i).lower j) →
      (∀ i j, (E i).lower j = (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j ∨
        (fat : ℤ) ≤ (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j - (E i).lower j) →
      (∀ i j, (E i).upper j = (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j ∨
        (fat : ℤ) ≤ (E i).upper j - (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j) →
      (∀ i j, (outerSide : ℤ) ≤ (E i).upper j - (E i).lower j) →
      (∀ i j, if corner i j then (E i).lower j + (outerSide : ℤ) ≤ (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j
        else (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j + (outerSide : ℤ) ≤ (E i).upper j) →
      ∀ (i : κ) (reflected : Bool),
      ∃ X : ExteriorReceiver P M a K gap (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)),
        X.source = nativeCapInsetCornerWindow (nativeRoomStart room i) (nativeRoomHeight room i) depth side receiverPad reflected (corner i) (E i) ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapInsetCornerAnchor (E i) side receiverPad (corner i) j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapInsetCornerAnchor (E i) side receiverPad (corner i) j + (side : ℤ)) ∧
        FiniteRegionTiling P (((tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)).finsetCells \
          (physical i).finsetCells) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          ((tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)).finsetCells \ (physical i).finsetCells) := by
  classical
  obtain ⟨D₀, hD₀, init⟩ := hP.exists_insetNativePrismOutlet_three
  refine ⟨D₀, hD₀, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a hA haM oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := init a hA haM oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap outputHeight receiverPad hGap hOutput depth side outerSide mesh hFatMesh hClearMesh hDepthMesh κ ι _
    ambient physical room capDepth normalPeriod lo hi phase G J R normal own N rodCount escapeGap margin length
    q y level spineY S hEscapeGap hMargin hYUpper hOld E corner hE hQInside hYInside hRoom hLower hUpper hWidth hCorner i reflected
  let B := RodPrivateColumns.transverse ambient
  let T := nativeRoomBase room i
  let D : ℤ := (PrivateColumnPlacement.lookupWidth N (N + rodCount) mesh
    (wholeFingerWidth oldBound mesh capDepth) mesh escapeGap : ℤ) + margin
  let r : ℤ := SparseDetours.reach N mesh mesh mesh escapeGap
  have hHeight : (mesh : ℕ) ≤ nativeRoomHeight room i := by
    apply Int.ofNat_le.mp
    rw [G.source_height_cast]
    exact G.fat i 0
  have hT : T.IsNestedIn (E i) := by
    have hTH : T.IsNestedIn (hull mesh T (q i) (y i)) := by
      intro j
      have ht : T.lower j ≤ T.upper j := (S.sourceInside i j).2.1
      fin_cases j
      · exact ⟨min_le_left _ _, ht, le_max_left _ _⟩
      · exact ⟨(min_le_left _ _).trans (min_le_left _ _), ht,
          (le_max_left _ _).trans (le_max_left _ _)⟩
    exact fun j => ⟨((hE i).1 j).1.trans (hTH j).1, (hTH j).2.1,
      (hTH j).2.2.trans ((hE i).1 j).2.2⟩
  have hQNear (j : Fin 2) : |q i j - T.lower j| ≤ D :=
    (S.native.columns i (Finset.mem_univ _) j).2.2.1
  have hY : |y i - T.lower 1| ≤ r := S.native.escape.near i (Finset.mem_univ _)
  have hAmbient : (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)).IsNestedIn ambient := by
    intro j
    refine Fin.cases ?_ (fun k => (hE i).2 k) j
    change ambient.lower 0 ≤ nativeRoomStart room i ∧ nativeRoomStart room i ≤
      nativeRoomStart room i + (nativeRoomHeight room i : ℤ) ∧
      nativeRoomStart room i + (nativeRoomHeight room i : ℤ) ≤ ambient.upper 0
    rw [G.source_height_cast]
    have hn := G.inside i 0
    dsimp [nativeRoomStart]
    omega
  apply fill gap outputHeight receiverPad hGap hOutput (nativeRoomStart room i) (nativeRoomHeight room i) mesh
    T (E i) B ambient (physical i) (q i) (y i) D r reflected (corner i)
    mesh.pos hFatMesh (hFatMesh.trans hHeight) (hDepthMesh.trans hHeight) hT
    (fun j => G.fat i j.succ) (S.sourceX i) (hQInside i) (hYInside i)
    (by dsimp [D]; positivity) (SparseDetours.reach_nonneg _ _ _ _ _ mesh.pos)
    hQNear hY (hRoom i) (hLower i) (hUpper i)
    (G.lateralEndpoints i) (fun j => S.q_regular_cut_labels G.lateralEndpoints hMargin i j)
    (S.y_regular_cut_labels G.lateralEndpoints hYUpper i) (hWidth i) (hCorner i)
    (fun k hk j => (Int.ofNat_le.mpr hFatMesh).trans (G.selected_native_live_fat S hEscapeGap i k hk j))
    hAmbient
  · rw [G.nativeSourceBox_eq_room]
    exact G.contains i
  · exact hOld i
  · change ∀ j, ((physical i).lower j = (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).lower j ∧
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).lower j = ambient.lower j) ∨
      (clear : ℤ) ≤ (physical i).lower j - (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).lower j
    simpa only [G.nativeSourceBox_eq_room] using fun j =>
      (G.lowerClear i j).imp id (fun h => (Int.ofNat_le.mpr hClearMesh).trans h)
  · change ∀ j, ((physical i).upper j = (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).upper j ∧
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).upper j = ambient.upper j) ∨
      (clear : ℤ) ≤ (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).upper j - (physical i).upper j
    simpa only [G.nativeSourceBox_eq_room] using fun j =>
      (G.upperClear i j).imp id (fun h => (Int.ofNat_le.mpr hClearMesh).trans h)

end ContinuousRectangleTilings
