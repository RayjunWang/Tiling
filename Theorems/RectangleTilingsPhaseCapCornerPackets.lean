import Theorems.RectangleTilingsProjectedOverlapOutlet
import Theorems.RectangleTilingsPhaseCapCellOutlet
import Theorems.RectangleTilingsTailStrips

/-! A single literal wall corner sends its bounded charge inward across its
actual normal face. Its receiver keeps the same lateral grid footprint. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_phaseCapCornerPackets_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth faceWidth gap height : ℕ,
      0 < depth ∧ 0 < faceWidth ∧ 0 < height ∧ (M : ℕ) ∣ height ∧
    ∀ (C : HalfOpenLatticeBox 2) (start : ℤ) (capHeight : ℕ) (upper : Bool),
      depth ≤ capHeight → (∀ j, (faceWidth : ℤ) ≤ C.upper j - C.lower j) →
      let cap := tailPrismBox start capHeight C
      let receiver := tailPrismBox (if upper then start - (height : ℤ) else start + (capHeight : ℤ)) height C
      ∃ X : ExteriorReceiver P M a K gap cap,
        X.source = cap ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = height ∧
        X.receivingBox = receiver ∧ X.output ⊆ receiver.finsetCells ∧
        FiniteRegionTiling P (cap.finsetCells ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P cap.finsetCells := by
  obtain ⟨D, hD, select⟩ := hP.exists_positiveProjectedWindowOutlet_three
  refine ⟨D, hD, ?_⟩
  intro M hM hD
  obtain ⟨minimum, hMin, select⟩ := select M hM hD
  -- The same early aperture and receiving height serve both wall orientations.
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, fat, gap, hFat, _, select⟩ := select a ha haM 1
  let need := a * (M : ℕ) + gap
  let depth := max fat need
  let faceWidth := max fat (projectedOutletWindowWidth M a K gap)
  let height := need * (M : ℕ)
  have hNeed : 0 < need := (Nat.mul_pos (hMin.trans_le ha) M.pos).trans_le (Nat.le_add_right _ _)
  have hHeight : need ≤ height := Nat.le_mul_of_pos_right _ M.pos
  refine ⟨K, depth, faceWidth, gap, height, hFat.trans_le (le_max_left _ _),
    hFat.trans_le (le_max_left _ _), hNeed.trans_le hHeight, dvd_mul_left _ _, ?_⟩
  intro C start capHeight upper hCap hWide cap receiver
  have hBox : ∀ j, (fat : ℤ) ≤ cap.upper j - cap.lower j := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (fat : ℤ) ≤ start + (capHeight : ℤ) - start
      simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr ((le_max_left _ _).trans hCap))
    · exact (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWide k)
  let A := ExteriorFatChart.singleBox fat cap hBox
  have hWin (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ cap.upper j - cap.lower j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    have h := (Int.ofNat_le.mpr (le_max_right fat (projectedOutletWindowWidth M a K gap))).trans (hWide k)
    simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  have hDepth : (need : ℤ) ≤ cap.upper 0 - cap.lower 0 := by
    change (need : ℤ) ≤ start + (capHeight : ℤ) - start
    simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr ((le_max_right _ _).trans hCap))
  have hNest : cap.IsNestedIn cap := fun j => ⟨le_rfl,
    le_of_sub_nonneg ((Int.natCast_nonneg fat).trans (hBox j)), le_rfl⟩
  obtain ⟨X, hX, hAxis, hUpper, hH, _, hTile, hCharge⟩ :=
    select gap height le_rfl hHeight cap A (0 : Fin 1) cap 0 upper le_rfl
      (fun _ h => h) hNest hNest
      (by cases upper <;> rfl) hDepth hWin
  have hR : X.receivingBox = receiver := by
    change cap.farLayerBox X.axis X.reflected X.height = receiver
    rw [hAxis, hUpper, hH]
    apply HalfOpenLatticeBox.ext <;> funext j <;>
      refine Fin.cases ?_ (fun k => ?_) j
    · cases upper <;> simp [cap, receiver, tailPrismBox]
    · cases upper <;> simp [cap, receiver, tailPrismBox, HalfOpenLatticeBox.farLayerBox,
        HalfOpenLatticeBox.axisSlab]
    · cases upper <;> simp [cap, receiver, tailPrismBox]
    · cases upper <;> simp [cap, receiver, tailPrismBox, HalfOpenLatticeBox.farLayerBox,
        HalfOpenLatticeBox.axisSlab]
  exact ⟨X, hX, hAxis, hUpper, hH, hR, hR ▸ X.output_subset_receivingBox, hTile, hCharge⟩

end ContinuousRectangleTilings
