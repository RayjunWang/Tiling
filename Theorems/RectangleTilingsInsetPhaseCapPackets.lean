import Theorems.RectangleTilingsPhaseCapCornerPackets

/-! A cap corner emits from the literal subwindow in the aligned inner
base. Its old packet gap and positive depth are chosen early. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_insetPhaseCapPackets_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ gap height : ℕ, clear ≤ gap → a * (M : ℕ) + gap ≤ height →
    let depth := max fat (a * (M : ℕ) + gap)
    let faceWidth := projectedOutletWindowWidth M a K gap
    ∀ (C F : HalfOpenLatticeBox 2) (start : ℤ) (capHeight : ℕ) (upper : Bool),
      F.IsNestedIn C → depth ≤ capHeight →
      (∀ j, ((max fat faceWidth : ℕ) : ℤ) ≤ F.upper j - F.lower j) →
      let cap := tailPrismBox start capHeight C
      let receiver := tailPrismBox (if upper then start - (height : ℤ) else start + (capHeight : ℤ)) height C
      ∃ X : ExteriorReceiver P M a K gap cap,
        X.source = tailPrismBox start capHeight F ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = height ∧
        X.receivingBox = receiver ∧
        (∀ j : Fin 2, F.lower j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ F.upper j) ∧
        FiniteRegionTiling P (cap.finsetCells ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P cap.finsetCells := by
  obtain ⟨D, hD, select⟩ := hP.exists_positiveProjectedWindowOutlet_three
  refine ⟨D, hD, ?_⟩
  intro M hM hD
  obtain ⟨minimum, hMin, select⟩ := select M hM hD
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, fat, clear, hFat, hClear, select⟩ := select a ha haM 1
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hGap hHeight depth faceWidth C F start capHeight upper hFC hCap hWide cap receiver
  have hBox : ∀ j, (fat : ℤ) ≤ cap.upper j - cap.lower j := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (fat : ℤ) ≤ start + (capHeight : ℤ) - start
      simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr ((le_max_left _ _).trans hCap))
    · change (fat : ℤ) ≤ C.upper k - C.lower k
      have hW := (Int.ofNat_le.mpr (le_max_left fat faceWidth)).trans (hWide k)
      have h := hFC k
      omega
  let A := ExteriorFatChart.singleBox fat cap hBox
  let S := tailPrismBox start capHeight F
  have hWin (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    have h := (Int.ofNat_le.mpr (le_max_right fat faceWidth)).trans (hWide k)
    simpa only [faceWidth, projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  have hDepth : ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ S.upper 0 - S.lower 0 := by
    change _ ≤ start + (capHeight : ℤ) - start
    simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr ((le_max_right _ _).trans hCap))
  have hNest : cap.IsNestedIn cap := fun j => ⟨le_rfl,
    le_of_sub_nonneg ((Int.natCast_nonneg fat).trans (hBox j)), le_rfl⟩
  have hSource : S.IsNestedIn cap := by
    intro j
    refine Fin.cases ?_ (fun k => hFC k) j
    exact ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _), le_rfl⟩
  obtain ⟨X, hX, hAxis, hUpper, hH, hFrame, hTile, hCharge⟩ :=
    select gap height hGap hHeight cap A (0 : Fin 1) S 0 upper le_rfl (fun _ h => h) hNest hSource
      (by cases upper <;> rfl) hDepth hWin
  have hR : X.receivingBox = receiver := by
    change cap.farLayerBox X.axis X.reflected X.height = receiver
    rw [hAxis, hUpper, hH]
    apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun k => ?_) j
    · cases upper <;> simp [cap, receiver, tailPrismBox]
    · cases upper <;> simp [cap, receiver, tailPrismBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab]
    · cases upper <;> simp [cap, receiver, tailPrismBox]
    · cases upper <;> simp [cap, receiver, tailPrismBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab]
  exact ⟨X, hX, hAxis, hUpper, hH, hR, fun j => hFrame j.succ j.succ_ne_zero, hTile, hCharge⟩

end ContinuousRectangleTilings
