import Theorems.RectangleTilingsProjectedCapBandScales
import Theorems.RectangleTilingsAlignedHeterogeneousProducerPacketFill

/-! The common late collector scale and guard inequalities. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours PrivateColumnPlacement RodTerminalEscapes

structure ProjectedSpineLateScales (mesh : ℕ+) (frameBound rodBound N K depth earlyGap nativeBound : ℕ) where
  collarHeight : ℕ
  gap : ℕ
  margin : ℕ
  length : ℕ
  lateral : ℕ
  normal : ℕ
  guard : ℕ
  lead : ℕ
  heightAtLeast : (mesh : ℕ) ≤ collarHeight
  heightFloor : depth ≤ collarHeight
  heightAligned : (mesh : ℕ) ∣ collarHeight
  gapAtLeast : (mesh : ℕ) ≤ gap
  gapFloor : earlyGap ≤ gap
  marginAtLeast : (mesh : ℕ) ≤ margin
  marginAligned : (mesh : ℕ) ∣ margin
  lengthAtLeast : (mesh : ℕ) ≤ length
  lengthAligned : (mesh : ℕ) ∣ length
  guardPositive : 0 < guard
  leadFloor : guard + depth ≤ lead
  leadAligned : (mesh : ℕ) ∣ lead
  seed :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    radius N K mesh w mesh gap margin + gap + ((collarHeight + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ)
  pair :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    2 * radius N K mesh w mesh gap margin + gap + 2 * ((collarHeight + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ)
  column :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    2 * (lookupWidth N (N + K) mesh w mesh gap : ℤ) + mesh + 2 * margin ≤ (lateral : ℤ)
  escape :
    2 * reach N mesh mesh mesh gap + mesh ≤ (lateral : ℤ)
  spine :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    2 * PrivateSpinePlacement.searchRadius N K mesh w mesh gap + mesh + 2 * margin ≤ (lateral : ℤ)
  endRoom : ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ (lateral : ℤ)
  radiusRoom :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    (w : ℤ) + 2 * radius N K mesh w mesh gap margin < (lateral : ℤ)
  backbone :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    2 * reach (N + 1) 1 (PrivateWrapper.selectedHullBound N K mesh w mesh gap margin) 1 0 + 1 ≤ (lateral : ℤ)
  movieRoom : (PrivateCommonInterval.budget N K mesh length (collarHeight + rodBound) gap : ℤ) +
    mesh + 2 * margin ≤ (normal : ℤ)
  nativeRoom : ((nativeBound + 2 * collarHeight : ℕ) : ℤ) ≤ (normal : ℤ)

theorem exists_projectedSpineLateScales (mesh : ℕ+) (frameBound rodBound N K depth earlyGap nativeBound : ℕ) :
    Nonempty (ProjectedSpineLateScales mesh frameBound rodBound N K depth earlyGap nativeBound) := by
  obtain ⟨h, g, margin, len, lat, norm, guard, lead, hMin, hDepth, hAlign, gMin, gDepth, _,
    mMin, _, mAlign, lenMin, _, lenAlign, gPos, leadFloor, leadAlign, seed, pair, col, esc, sp,
    finish, radiusRoom, back, movieRoom, nativeRoom⟩ :=
    exists_selectedProducerScalarBudget mesh frameBound rodBound N K depth earlyGap mesh mesh depth nativeBound
  exact ⟨⟨h, g, margin, len, lat, norm, guard, lead, hMin, hDepth, hAlign, gMin, gDepth, mMin, mAlign,
    lenMin, lenAlign, gPos, leadFloor, leadAlign, seed, pair, col, esc, sp, finish, radiusRoom, back, movieRoom,
    nativeRoom⟩⟩

end ContinuousRectangleTilings

