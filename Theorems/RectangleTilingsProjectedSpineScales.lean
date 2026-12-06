import Theorems.RectangleTilingsRealizedNativePhaseOutlets
import Theorems.RectangleTilingsRealizedBilateralInsetCapRelays
import Theorems.RectangleTilingsSelectedProducerScalarBudget
import Theorems.RectangleTilingsRawNativeCollectorGeometry

/-! Choose the native outlet width and cap short dimensions before the
second collector guard, and reserve the cap bands after that guard. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours

private def phaseSpineMultiple (step : ℕ+) (floor : ℕ) : ℕ+ :=
  ⟨(step : ℕ) * (floor + 1), Nat.mul_pos step.pos (Nat.succ_pos _)⟩

private theorem phaseSpineMultiple_ge (step : ℕ+) (floor : ℕ) :
    floor ≤ (phaseSpineMultiple step floor : ℕ) := by
  have h := Nat.mul_le_mul_right (floor + 1) (show 1 ≤ (step : ℕ) from step.pos)
  simpa only [phaseSpineMultiple, one_mul] using (Nat.le_succ floor).trans (by simpa only [one_mul] using h)

private theorem phaseSpineMultiple_dvd (step : ℕ+) (floor : ℕ) :
    (step : ℕ) ∣ (phaseSpineMultiple step floor : ℕ) :=
  dvd_mul_right _ _

structure ProjectedSpineEarlyScales (M fine : ℕ+) (a nativeK capK nativeFat capFat packetGap
    physicalBound rodBound capDepth n k : ℕ) where
  firstMesh : ℕ+
  capHeight : ℕ+
  capWidth : ℕ+
  nativePad : ℕ
  firstPeriod : (M : ℕ) ∣ (firstMesh : ℕ)
  firstFat : nativeFat ≤ (firstMesh : ℕ)
  firstDepth : a * (M : ℕ) + packetGap ≤ (firstMesh : ℕ)
  firstGap : packetGap ≤ (firstMesh : ℕ)
  firstRods : rodBound ≤ wholeFingerWidth physicalBound firstMesh capDepth
  capHeightPeriod : (M : ℕ) ∣ (capHeight : ℕ)
  capHeightFloor : max capFat (a * (M : ℕ) + packetGap) ≤ (capHeight : ℕ)
  capWidthGrid : (fine : ℕ) ∣ (capWidth : ℕ)
  capWidthFloor : max capFat (projectedOutletWindowWidth M a capK packetGap) ≤ (capWidth : ℕ)
  nativePadFine : (fine : ℕ) ≤ nativePad
  nativePadFrame :
    (2 * (a * (M : ℕ) + packetGap) + 2 * packetGap +
      nativeK * (a * (M : ℕ) + (M : ℕ) + packetGap)) + 2 * (2 * (fine : ℕ)) ≤ nativePad
  nativePadFat : nativeFat ≤ nativePad
  nativePadClearance :
    let mesh := (firstMesh : ℕ)
    let width := wholeFingerWidth physicalBound mesh capDepth
    let gap := 3 * mesh + 1
    2 * ((PrivateColumnPlacement.lookupWidth n (n + k) mesh width mesh gap : ℤ) +
      mesh + reach n mesh mesh mesh gap) < (nativePad : ℤ)

def projectedSpineEarlyScales (M fine : ℕ+) (a nativeK capK nativeFat capFat packetGap
    physicalBound rodBound capDepth n k : ℕ) :
    ProjectedSpineEarlyScales M fine a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k := by
  let depth := a * (M : ℕ) + packetGap
  let side := 2 * depth + 2 * packetGap + nativeK * (a * (M : ℕ) + (M : ℕ) + packetGap)
  let need := nativeFat + depth + packetGap + rodBound
  let first := phaseSpineMultiple M need
  let mw := wholeFingerWidth physicalBound first capDepth
  let gap := 3 * (first : ℕ) + 1
  let tol : ℤ := 2 * ((PrivateColumnPlacement.lookupWidth n (n + k) first mw first gap : ℤ) +
    first + reach n first first first gap)
  let pad := tol.toNat + (fine : ℕ) + side + 2 * (2 * (fine : ℕ)) + nativeFat + 1
  have hFirst : need ≤ (first : ℕ) := phaseSpineMultiple_ge M need
  have hTol : tol ≤ (tol.toNat : ℤ) := by omega
  refine ⟨first, phaseSpineMultiple M (max capFat depth),
    phaseSpineMultiple fine (max capFat (projectedOutletWindowWidth M a capK packetGap)),
    pad, phaseSpineMultiple_dvd M need, ?_, ?_, ?_, ?_,
    phaseSpineMultiple_dvd M _, phaseSpineMultiple_ge M _,
    phaseSpineMultiple_dvd fine _, phaseSpineMultiple_ge fine _, ?_, ?_, ?_, ?_⟩
  · dsimp only [need] at hFirst
    omega
  · dsimp only [need] at hFirst
    exact (by omega : depth ≤ (first : ℕ))
  · dsimp only [need] at hFirst
    omega
  · dsimp only [need] at hFirst
    dsimp only [wholeFingerWidth, wholeFingerExpansion]
    omega
  · dsimp only [pad]
    omega
  · dsimp only [pad, side, depth]
    omega
  · dsimp only [pad]
    omega
  · change tol < (pad : ℤ)
    dsimp only [pad]
    push_cast
    omega

namespace ProjectedSpineEarlyScales

variable {M fine : ℕ+} {a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k : ℕ}

def nativeReach
    (S : ProjectedSpineEarlyScales M fine a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k) : ℤ :=
  (3 * (wholeFingerExpansion S.firstMesh capDepth : ℤ) +
    RodTerminalEscapes.radius n k S.firstMesh
      (wholeFingerWidth physicalBound S.firstMesh capDepth) S.firstMesh (3 * (S.firstMesh : ℕ) + 1) S.firstMesh) +
    ((S.nativePad + (fine : ℕ) : ℕ) : ℤ)

def outputFrameBound
    (S : ProjectedSpineEarlyScales M fine a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k) : ℕ :=
  max (2 * (a * (M : ℕ) + packetGap) + 2 * packetGap + nativeK * (a * (M : ℕ) + (M : ℕ) + packetGap))
    S.capWidth

def mixedRodBound
    (S : ProjectedSpineEarlyScales M fine a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k) : ℕ :=
  rodBound + (physicalBound + 2 * S.nativeReach.toNat) +
    max (S.capHeight : ℕ) (max (S.capWidth : ℕ) (3 * (fine : ℕ)))

end ProjectedSpineEarlyScales

end ContinuousRectangleTilings

