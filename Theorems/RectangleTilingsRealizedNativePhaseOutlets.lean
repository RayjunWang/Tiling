import Theorems.RectangleTilingsSelectedInsetNativeOutlets
import Theorems.RectangleTilingsSelectedNativeFullPhaseEnclosures
import Theorems.RectangleTilingsPhaseCapExactGridReserve

/-! Choose and tile the full native regions, keeping their original
physical holes and their actual inward packet faces. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem TwoAxisCondition.exists_realizedNativePhaseOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ bound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ packetGap outputHeight receiverPad : ℕ, clear ≤ packetGap → a * M + packetGap ≤ outputHeight →
      let depth := a * M + packetGap
      let side := 2 * depth + 2 * packetGap + K * (a * M + M + packetGap)
      let outerSide := side + 2 * receiverPad
      ∀ (firstMesh : ℕ+), fat ≤ (firstMesh : ℕ) → clear ≤ (firstMesh : ℕ) → depth ≤ (firstMesh : ℕ) →
      ∀ {κ ι : Type} [Fintype κ] {A : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {capDepth period : ℕ} {lo hi phase : ℤ}
        (G : RawWholeFingerGeometry firstMesh bound capDepth A physical room lo hi phase period)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse A) lo hi phase
          N rodCount firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin length q y level spineY),
      (firstMesh : ℕ) ≤ gap → (firstMesh : ℕ) ≤ margin → (∀ i, y i + 2 * (firstMesh : ℤ) ≤ A.upper 2) →
      (∀ i j, (minimum : ℤ) ≤ (physical i).upper j - (physical i).lower j ∧
        (physical i).upper j - (physical i).lower j ≤ (bound : ℤ)) →
      ∀ (B : HalfOpenLatticeBox 2) (lateralPhase : Site 3) (fine pad rim : ℕ) (reflected : κ → Bool),
      0 < fine → fine ≤ pad → 2 * fine ≤ rim → outerSide ≤ pad → fat ≤ pad →
      (∀ j, B.lower j - A.lower j.succ ≤ (receiverPad : ℤ) ∧ A.upper j.succ - B.upper j ≤ (receiverPad : ℤ)) →
      let H := wholeNativeEnclosure firstMesh room q y
      let expansion := 3 * (wholeFingerExpansion firstMesh capDepth : ℤ) +
        RodTerminalEscapes.radius N rodCount firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin
      let total := expansion + ((pad + fine : ℕ) : ℤ)
      let D₁ : ℤ := (PrivateColumnPlacement.lookupWidth N (N + rodCount) firstMesh
        (wholeFingerWidth bound firstMesh capDepth) firstMesh gap : ℤ) + margin
      let D₂ : ℤ := reach N firstMesh firstMesh firstMesh gap
      2 * (D₁ + D₂) < (pad : ℤ) →
      (∀ j ≠ (0 : Fin 3), (bound : ℤ) + 2 * expansion < A.upper j - A.lower j) →
      (∀ i j, j ≠ (0 : Fin 3) →
        ((physical i).lower j = A.lower j ∨ total + (rim : ℤ) ≤ (physical i).lower j - A.lower j) ∧
        ((physical i).upper j = A.upper j ∨ total + (rim : ℤ) ≤ A.upper j - (physical i).upper j)) →
      ∃ (E : κ → HalfOpenLatticeBox 3) (window : κ → HalfOpenLatticeBox 2)
        (X : ∀ i, ExteriorReceiver P M a K packetGap (E i)),
        (∀ i, (physical i).IsNestedIn (E i) ∧ (E i).IsNestedIn A) ∧
        (∀ i, (E i).lower 0 = (room i).lower 0 ∧ (E i).upper 0 = (room i).upper 0) ∧
        (∀ i j, (physical i).lower j - (E i).lower j ≤ total ∧ (E i).upper j - (physical i).upper j ≤ total) ∧
        (∀ i (j : Fin 2), (outerSide : ℤ) ≤ (E i).upper j.succ - (E i).lower j.succ) ∧
        (∀ i (j : Fin 2), let k := j.succ
          ((E i).lower k = A.lower k ∨ (rim : ℤ) ≤ (E i).lower k - A.lower k) ∧
          ((E i).upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - (E i).upper k) ∧
          (E i).lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) fine ∧
          (E i).upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) fine) ∧
        (∀ i, (window i).IsNestedIn B ∧ (window i).IsNestedIn (tailLatticeBox (E i)) ∧
          (∀ j, (window i).upper j - (window i).lower j = (side : ℤ)) ∧
          (∀ j : Fin 2, (window i).lower j ≤ (X i).frame.frame.box.lower j.succ ∧
            (X i).frame.frame.box.upper j.succ ≤ (window i).upper j)) ∧
        (∀ i, (X i).axis = 0 ∧ (X i).reflected = reflected i ∧ (X i).height = outputHeight ∧
          FiniteRegionTiling P (((E i).finsetCells \ (physical i).finsetCells) ∪ (X i).output)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_selectedInsetNativeOutlets_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, init⟩ := init M hM hDM
  refine ⟨minimum, hMin, fun a ha haM bound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := init a ha haM bound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro packetGap outputHeight receiverPad hGap hOutput depth side outerSide firstMesh hFatM hClearM hDepthM
    κ ι _ A physical room capDepth period lo hi phase G J R normal own N rodCount gap margin length q y level spineY S
    hGapM hMargin hYupper hOld B lateralPhase fine pad rim reflected hFine hPad hRim hOuter hFatPad hCore
    H expansion total D₁ D₂ hRoom hAmbient hWall
  obtain ⟨E, corner, hAll, hNormal, hExpansion, hFaces⟩ :=
    G.exists_selectedNativeFullPhaseEnclosures S lateralPhase fine pad rim hFine hPad hRim (fun i j => (hOld i j).2)
      hAmbient hWall
  let E₂ := fun i => tailLatticeBox (E i)
  let T := nativeRoomBase room
  let L := fun i => hull firstMesh (T i) (q i) (y i)
  have hHull (i : κ) : (L i).IsNestedIn (E₂ i) ∧ (E₂ i).IsNestedIn (RodPrivateColumns.transverse A) :=
    ⟨fun j => (hAll i).2.1 j.succ, fun j => (hAll i).2.2 j.succ⟩
  have hPositivePad : (0 : ℤ) < pad := Int.natCast_pos.mpr (hFine.trans_le hPad)
  have hPositiveMargin : (0 : ℤ) < margin := Int.natCast_pos.mpr (firstMesh.pos.trans_le hMargin)
  have hQin (i : κ) (j : Fin 2) :
      (E₂ i).lower j < q i j ∧ q i j + (firstMesh : ℤ) < (E₂ i).upper j := by
    have hRange := S.native.columns i (Finset.mem_univ _) j
    have hFace := hFaces i j
    have hQ (k : Fin 2) : (L i).lower k ≤ q i k ∧ q i k + (firstMesh : ℤ) ≤ (L i).upper k := by
      fin_cases k
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    have hr := hQ j
    change (H i).lower j.succ ≤ q i j ∧ q i j + (firstMesh : ℤ) ≤ (H i).upper j.succ at hr
    dsimp only [H] at hr
    change A.lower j.succ + (margin : ℤ) ≤ q i j ∧ _ at hRange
    have hu : q i j + (firstMesh : ℤ) + margin ≤ A.upper j.succ := hRange.2.1
    change (E i).lower j.succ < q i j ∧ q i j + (firstMesh : ℤ) < (E i).upper j.succ
    constructor
    · rcases hFace.1 with hh | hh <;> omega
    · rcases hFace.2.1 with hh | hh <;> omega
  have hYin (i : κ) : (E₂ i).lower 1 ≤ y i ∧ y i + (firstMesh : ℤ) ≤ (E₂ i).upper 1 :=
    ⟨((hHull i).1 1).1.trans (min_le_right _ _),
      (le_max_right _ _).trans ((hHull i).1 1).2.2⟩
  have hTl (i : κ) (j : Fin 2) : (L i).lower j ≤ (T i).lower j ∧
      (T i).upper j ≤ (L i).upper j := by
    fin_cases j
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  have hWidth (i : κ) (j : Fin 2) : (outerSide : ℤ) ≤ (E₂ i).upper j - (E₂ i).lower j := by
    have hw := (hFaces i j).2.2.2.2.2.2.2
    change (L i).upper j - (L i).lower j + (pad : ℤ) ≤ (E₂ i).upper j - (E₂ i).lower j at hw
    have hh := ((hHull i).1 j).2.1
    have hp : (outerSide : ℤ) ≤ pad := Int.ofNat_le.mpr hOuter
    omega
  have hClock (i : κ) (j : Fin 2) : (T i).upper j - (T i).lower j + 2 * (D₁ + D₂) <
      (E₂ i).upper j - (E₂ i).lower j := by
    have ht := hTl i j
    have hw := (hFaces i j).2.2.2.2.2.2.2
    change (L i).upper j - (L i).lower j + (pad : ℤ) ≤ (E₂ i).upper j - (E₂ i).lower j at hw
    omega
  have hLower (i : κ) (j : Fin 2) : (E₂ i).lower j = (L i).lower j ∨
      (fat : ℤ) ≤ (L i).lower j - (E₂ i).lower j :=
    (hFaces i j).1.imp And.left ((Int.ofNat_le.mpr hFatPad).trans ·)
  have hUpper (i : κ) (j : Fin 2) : (E₂ i).upper j = (L i).upper j ∨
      (fat : ℤ) ≤ (E₂ i).upper j - (L i).upper j :=
    (hFaces i j).2.1.imp And.left ((Int.ofNat_le.mpr hFatPad).trans ·)
  have hCorner (i : κ) (j : Fin 2) : if corner i j then (E₂ i).lower j + (outerSide : ℤ) ≤ (L i).lower j
      else (L i).upper j + (outerSide : ℤ) ≤ (E₂ i).upper j := by
    have h := (hFaces i j).2.2.2.2.2.2.1
    have hp : (outerSide : ℤ) ≤ pad := Int.ofNat_le.mpr hOuter
    cases hc : corner i j <;> simp only [hc, Bool.false_eq_true, if_false, if_true] at h ⊢
    · change (H i).upper j.succ + (outerSide : ℤ) ≤ (E i).upper j.succ
      dsimp only [H]
      omega
    · change (E i).lower j.succ + (outerSide : ℤ) ≤ (H i).lower j.succ
      dsimp only [H]
      omega
  have hEbox (i : κ) : tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E₂ i) = E i := by
    rw [tailPrismBox_tailLatticeBox]
    apply HalfOpenLatticeBox.ext <;> funext j
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact (hNormal i).1.symm
      · simp [HalfOpenLatticeBox.axisSlab]
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [HalfOpenLatticeBox.axisSlab, Function.update_self, G.source_height_cast]
        have hh := (hNormal i).2
        dsimp only [nativeRoomStart]
        omega
      · simp [HalfOpenLatticeBox.axisSlab]
  let window (i : κ) := nativeCapInsetCornerBase (E₂ i) side receiverPad (corner i)
  have make (i : κ) : ∃ X : ExteriorReceiver P M a K packetGap (E i),
      X.axis = 0 ∧ X.reflected = reflected i ∧ X.height = outputHeight ∧
      (∀ j : Fin 2, (window i).lower j ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ (window i).upper j) ∧
      FiniteRegionTiling P (((E i).finsetCells \ (physical i).finsetCells) ∪ X.output) := by
    rw [← hEbox i]
    obtain ⟨X, _, hAxis, hRef, hHeight, hFrame, hPositive, _⟩ :=
      fill packetGap outputHeight receiverPad hGap hOutput firstMesh hFatM hClearM hDepthM G S hGapM hMargin hYupper hOld
        E₂ corner hHull hQin hYin hClock hLower hUpper hWidth hCorner i (reflected i)
    exact ⟨X, hAxis, hRef, hHeight, hFrame, hPositive⟩
  choose X hX hRef hHeight hFrame hPositive using make
  refine ⟨E, window, X, (fun i => ⟨fun j => ⟨((hAll i).2.1 j).1.trans ((hAll i).1 j).1,
    ((hAll i).1 j).2.1, ((hAll i).1 j).2.2.trans ((hAll i).2.1 j).2.2⟩, (hAll i).2.2⟩),
    hNormal, hExpansion, hWidth, ?_, ?_, (fun i => ⟨hX i, hRef i, hHeight i, hPositive i⟩)⟩
  · intro i j k
    exact ⟨(hFaces i j).2.2.1, (hFaces i j).2.2.2.1, (hFaces i j).2.2.2.2.1, (hFaces i j).2.2.2.2.2.1⟩
  · refine fun i => ⟨nativeCapInsetCornerBase_nested_core _ B (E₂ i) side receiverPad (corner i)
      (hHull i).2 hCore (hWidth i), ?_, ?_, hFrame i⟩
    · exact nativeCapInsetCornerBase_nested_core (E₂ i) (E₂ i) (E₂ i) side receiverPad (corner i)
        (fun j => ⟨le_rfl, ((hAll i).2.2 j.succ).2.1, le_rfl⟩)
        (fun _ => by simpa only [sub_self] using (And.intro (Int.natCast_nonneg receiverPad) (Int.natCast_nonneg receiverPad)))
        (hWidth i)
    · intro j
      simp [window, nativeCapInsetCornerBase, square]

end ContinuousRectangleTilings

