import Theorems.RectangleTilingsSelectedLiteralProducerOuterGeometry

/-! The late collector parameters can be chosen simultaneously before
the ambient dimensions. The cap lead is chosen last and does not enter
the rod-width input, so there is no feedback through that lead. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedProducerScalarBudget (mesh : ℕ+) (frameBound rodBound N K : ℕ)
    (collarFloor gapFloor marginFloor lengthFloor seedDepthFloor nativeBound : ℕ) :
    ∃ height gap margin length lateralMin normalMin guard lead : ℕ,
      (mesh : ℕ) ≤ height ∧ collarFloor ≤ height ∧ (mesh : ℕ) ∣ height ∧
      (mesh : ℕ) ≤ gap ∧ gapFloor ≤ gap ∧ (mesh : ℕ) ∣ gap ∧
      (mesh : ℕ) ≤ margin ∧ marginFloor ≤ margin ∧ (mesh : ℕ) ∣ margin ∧
      (mesh : ℕ) ≤ length ∧ lengthFloor ≤ length ∧ (mesh : ℕ) ∣ length ∧
      0 < guard ∧ guard + seedDepthFloor ≤ lead ∧ (mesh : ℕ) ∣ lead ∧
      let width := frameBound + 4 * (mesh : ℕ) + rodBound
      let r := radius N K mesh width mesh gap margin
      r + gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ) ∧
      2 * r + gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ) ∧
      2 * (lookupWidth N (N + K) mesh width mesh gap : ℤ) + mesh + 2 * margin ≤ (lateralMin : ℤ) ∧
      2 * reach N mesh mesh mesh gap + mesh ≤ (lateralMin : ℤ) ∧
      2 * PrivateSpinePlacement.searchRadius N K mesh width mesh gap + mesh + 2 * margin ≤ (lateralMin : ℤ) ∧
      ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ (lateralMin : ℤ) ∧
      (width : ℤ) + 2 * r < (lateralMin : ℤ) ∧
      2 * reach (N + 1) 1 (PrivateWrapper.selectedHullBound N K mesh width mesh gap margin) 1 0 + 1 ≤ (lateralMin : ℤ) ∧
      (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ (normalMin : ℤ) ∧
      ((nativeBound + 2 * height : ℕ) : ℤ) ≤ (normalMin : ℤ) := by
  let height : ℕ := mesh * (collarFloor + 1)
  let gap : ℕ := mesh * (gapFloor + 1)
  let margin : ℕ := mesh * (marginFloor + 1)
  let length : ℕ := mesh * (lengthFloor + 1)
  let width := frameBound + 4 * (mesh : ℕ) + rodBound
  let r := radius N K mesh width mesh gap margin
  let guard : ℕ := (2 * r + gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)).toNat + 1
  let lead : ℕ := mesh * (guard + seedDepthFloor + 1)
  let need₁ : ℤ := 2 * (lookupWidth N (N + K) mesh width mesh gap : ℤ) + mesh + 2 * margin
  let need₂ : ℤ := 2 * reach N mesh mesh mesh gap + mesh
  let need₃ : ℤ := 2 * PrivateSpinePlacement.searchRadius N K mesh width mesh gap + mesh + 2 * margin
  let need₄ : ℤ := ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ)
  let need₅ : ℤ := (width : ℤ) + 2 * r + 1
  let need₆ : ℤ := 2 * reach (N + 1) 1 (PrivateWrapper.selectedHullBound N K mesh width mesh gap margin) 1 0 + 1
  let lateralMin := need₁.toNat + need₂.toNat + need₃.toNat + need₄.toNat + need₅.toNat + need₆.toNat + 1
  let normalNeed : ℤ := (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin
  let normalMin : ℕ := normalNeed.toNat + nativeBound + 2 * height
  have mult (n : ℕ) : (mesh : ℕ) ≤ (mesh : ℕ) * (n + 1) ∧ n ≤ (mesh : ℕ) * (n + 1) := by
    have h₁ := Nat.le_mul_of_pos_right (mesh : ℕ) (by omega : 0 < n + 1)
    have h₂ := Nat.le_mul_of_pos_left (n + 1) mesh.pos
    exact ⟨h₁, (Nat.le_succ n).trans h₂⟩
  have hr : (0 : ℤ) ≤ r := by
    have hReach := reach_nonneg N mesh mesh mesh gap mesh.pos
    dsimp [r, radius]
    positivity
  have hPair : 2 * r + gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ) := by
    dsimp [guard]
    omega
  have hSeed : r + gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ) := by
    have hh : (0 : ℤ) ≤ ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) := Int.natCast_nonneg _
    omega
  have needBound (v : ℤ) : v ≤ (v.toNat : ℤ) := by omega
  have h₁ := needBound need₁
  have h₂ := needBound need₂
  have h₃ := needBound need₃
  have h₄ := needBound need₄
  have h₅ := needBound need₅
  have h₆ := needBound need₆
  have hNormal := needBound normalNeed
  have hHeightNonneg : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hGapNonneg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  have hMarginNonneg : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
  have hLengthNonneg : (0 : ℤ) ≤ length := Int.natCast_nonneg _
  refine ⟨height, gap, margin, length, lateralMin, normalMin, guard, lead,
    (mult collarFloor).1, (mult collarFloor).2, dvd_mul_right _ _,
    (mult gapFloor).1, (mult gapFloor).2, dvd_mul_right _ _,
    (mult marginFloor).1, (mult marginFloor).2, dvd_mul_right _ _,
    (mult lengthFloor).1, (mult lengthFloor).2, dvd_mul_right _ _,
    by dsimp [guard]; omega, (mult (guard + seedDepthFloor)).2, dvd_mul_right _ _,
    hSeed, hPair, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [lateralMin, normalMin, need₁, need₂, need₃, need₄, need₅, need₆, normalNeed,
    width, r, height, gap, margin, length] at *
  all_goals push_cast at *
  all_goals omega

end ContinuousRectangleTilings
