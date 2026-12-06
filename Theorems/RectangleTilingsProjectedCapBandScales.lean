import Theorems.RectangleTilingsProjectedNativeStage
import Theorems.RectangleTilingsWallTrimmedAlignedCore

/-! A cap band budget includes the entire normal extent of the two cap
families and the cost of separating their actual lateral envelopes. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours

structure ProjectedCapBandScales (M fine : ℕ+)
    (nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth : ℕ)
    (out lead guard depth earlyGap collectorLateral collectorNormal : ℕ) where
  margin : ℕ
  geometryGap : ℕ
  middleGap : ℕ
  marginAligned : (fine : ℕ) ∣ margin
  marginFloor : 3 * (fine : ℕ) + capFat ≤ margin
  geometryGuard : guard ≤ geometryGap
  geometryEarly : earlyGap ≤ geometryGap
  middleGuard : guard ≤ middleGap

namespace ProjectedCapBandScales

variable {M fine : ℕ+}
  {nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth : ℕ}
  {out lead guard depth earlyGap collectorLateral collectorNormal : ℕ}

variable (S : ProjectedCapBandScales M fine nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth
  out lead guard depth earlyGap collectorLateral collectorNormal)

def allowanceFor (rods : ℕ) : ℕ :=
  (rods + 1) * ((capHeight + lead + out + rodBound + 2 * S.geometryGap + 1) * (M : ℕ))

def bandSpan (rods : ℕ) : ℕ :=
  (M : ℕ) * (columnMin + S.allowanceFor rods)

def sideReach : ℤ :=
  reach rodCount fine rodBound wide S.geometryGap +
    ((2 * (fine : ℕ) + 3 * (fine : ℕ) + wide + S.margin : ℕ) : ℤ) + 3 * (fine : ℤ) + wide

def nativeRim : ℕ := (S.sideReach + (guard : ℤ)).toNat + 3 * (fine : ℕ)

def normalGuard : ℕ := capDepth + S.bandSpan rodCount + guard + depth

def normalSize : ℕ := 2 * S.bandSpan rodCount + S.middleGap + collectorNormal

def transverseSize : ℕ :=
  collectorLateral + 2 * (fine : ℕ) +
    (2 * reach rodCount fine rodBound wide S.geometryGap + (wide : ℤ) + 2 * (S.margin : ℤ)).toNat +
    (2 * S.sideReach + (guard : ℤ)).toNat + 4 * (fine : ℕ)

theorem bandSpan_mono : Monotone S.bandSpan := by
  intro x y hxy
  unfold bandSpan allowanceFor
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hxy)) _)

theorem nativeRim_spec :
    3 * (fine : ℕ) ≤ S.nativeRim ∧ S.sideReach + (guard : ℤ) ≤ (S.nativeRim : ℤ) := by
  unfold nativeRim
  constructor
  · omega
  · have h : S.sideReach + (guard : ℤ) ≤ ((S.sideReach + (guard : ℤ)).toNat : ℤ) := by omega
    push_cast
    omega

theorem normalSize_spec (rods : ℕ) (hRods : rods ≤ rodCount) :
    2 * S.bandSpan rods + S.middleGap ≤ S.normalSize ∧ collectorNormal ≤ S.normalSize := by
  have hm := S.bandSpan_mono hRods
  unfold normalSize
  omega

theorem exists_core (A : HalfOpenLatticeBox 3) (phase : Site 2)
    (hWide : ∀ j : Fin 2, (S.transverseSize : ℤ) ≤ A.upper j.succ - A.lower j.succ) :
    ∃ B : HalfOpenLatticeBox 2, B.IsNestedIn (tailLatticeBox A) ∧
      (∀ j, (collectorLateral : ℤ) ≤ B.upper j - B.lower j) ∧
      (∀ j, ((2 * (fine : ℕ) : ℕ) : ℤ) ≤ B.upper j - B.lower j) ∧
      (∀ j : Fin 2, (fine : ℤ) ≤ B.lower j - A.lower j.succ ∧
        (fine : ℤ) ≤ A.upper j.succ - B.upper j) ∧
      (∀ j : Fin 2, B.lower j - A.lower j.succ < ((2 * (fine : ℕ) : ℕ) : ℤ) ∧
        A.upper j.succ - B.upper j < ((2 * (fine : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, B.lower j ≡ phase j [ZMOD (fine : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (fine : ℤ)]) ∧
      (∀ j, 2 * reach rodCount fine rodBound wide S.geometryGap + (wide : ℤ) +
        2 * (S.margin : ℤ) ≤ B.upper j - B.lower j) ∧
      ∀ j : Fin 2, 2 * S.sideReach + (guard : ℤ) ≤ A.upper j.succ - A.lower j.succ := by
  let need := 2 * reach rodCount fine rodBound wide S.geometryGap + (wide : ℤ) + 2 * (S.margin : ℤ)
  let need' := 2 * S.sideReach + (guard : ℤ)
  let room := collectorLateral + 2 * (fine : ℕ) + need.toNat + need'.toNat
  have hw (j : Fin 2) : ((room + 4 * (fine : ℕ) : ℕ) : ℤ) ≤
      (tailLatticeBox A).upper j - (tailLatticeBox A).lower j := hWide j
  obtain ⟨B, hB, hbRoom, hInset, hPhase, hNear⟩ :=
    exists_wallTrimmedAlignedCore (tailLatticeBox A) phase fine room fine.pos hw
  have hs : need ≤ (need.toNat : ℤ) := by omega
  have ht : need' ≤ (need'.toNat : ℤ) := by omega
  refine ⟨B, hB, ?_, ?_, hInset, hNear, hPhase, ?_, ?_⟩
  · intro j
    have hb := hbRoom j
    dsimp only [room] at hb
    push_cast at hb
    omega
  · intro j
    have hb := hbRoom j
    dsimp only [room] at hb
    push_cast at hb ⊢
    omega
  · intro j
    change need ≤ B.upper j - B.lower j
    have hb := hbRoom j
    dsimp only [room] at hb
    push_cast at hb
    omega
  · intro j
    change need' ≤ A.upper j.succ - A.lower j.succ
    have hb := hw j
    change ((room + 4 * (fine : ℕ) : ℕ) : ℤ) ≤ A.upper j.succ - A.lower j.succ at hb
    dsimp only [room] at hb
    push_cast at hb
    omega

end ProjectedCapBandScales

def projectedCapBandScales (M fine : ℕ+)
    (nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth : ℕ)
    (out lead guard depth earlyGap collectorLateral collectorNormal : ℕ) :
    ProjectedCapBandScales M fine nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth
      out lead guard depth earlyGap collectorLateral collectorNormal := by
  let margin := (fine : ℕ) * (3 * (fine : ℕ) + capFat + 1)
  have hmul := Nat.mul_le_mul_right (3 * (fine : ℕ) + capFat + 1) (show 1 ≤ (fine : ℕ) from fine.pos)
  have hMargin : 3 * (fine : ℕ) + capFat ≤ margin := by
    dsimp only [margin]
    rw [one_mul] at hmul
    omega
  exact ⟨margin, guard + earlyGap, guard + out, dvd_mul_right _ _, hMargin,
    Nat.le_add_right _ _, Nat.le_add_left _ _, Nat.le_add_right _ _⟩

end ContinuousRectangleTilings

