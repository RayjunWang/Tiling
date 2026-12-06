import Theorems.RectangleTilingsProducerCollarInventory
import Theorems.RectangleTilingsNativePacketFrameBounds

/-! Explicit period-mesh transverse source rooms for unchanged producers.
Their size is fixed by the actual frame bound and the chosen late mesh;
there is no search or new position for any old packet fragment. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings.ExteriorReceiver

variable {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}

def sourceCollarSide (mesh bound : ℕ) : ℕ := (bound + 3) * mesh

def sourceCollarBase (X : ExteriorReceiver P M a K gap R) (mesh bound : ℕ) : HalfOpenLatticeBox 2 :=
  SparseDetours.square (sourceCollarSide mesh bound)
    (fun j => X.frame.frame.box.lower j.succ - (mesh : ℤ))

def sourceCollarBox (X : ExteriorReceiver P M a K gap R) (mesh bound height : ℕ) : HalfOpenLatticeBox 3 :=
  tailPrismBox (X.sourceCollarStart height) height (X.sourceCollarBase mesh bound)

theorem sourceCollarBase_width (X : ExteriorReceiver P M a K gap R) (mesh bound : ℕ) (j : Fin 2) :
    (X.sourceCollarBase mesh bound).upper j - (X.sourceCollarBase mesh bound).lower j =
      (sourceCollarSide mesh bound : ℤ) := by
  simp [sourceCollarBase, SparseDetours.square]

theorem sourceCollarBase_periodic (X : ExteriorReceiver P M a K gap R) (mesh bound : ℕ) (j : Fin 2) :
    (mesh : ℤ) ∣ (X.sourceCollarBase mesh bound).upper j - (X.sourceCollarBase mesh bound).lower j := by
  rw [X.sourceCollarBase_width]
  exact Int.natCast_dvd_natCast.mpr (dvd_mul_left mesh (bound + 3))

theorem sourceCollarBase_fat (X : ExteriorReceiver P M a K gap R) (mesh bound : ℕ) (j : Fin 2) :
    (mesh : ℤ) ≤ (X.sourceCollarBase mesh bound).upper j - (X.sourceCollarBase mesh bound).lower j := by
  rw [X.sourceCollarBase_width]
  exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_left mesh (by omega : 0 < bound + 3))

theorem sourceCollarBase_frame (X : ExteriorReceiver P M a K gap R)
    (mesh : ℕ+) (bound : ℕ)
    (hBound : ∀ j : Fin 2, X.frame.frame.box.upper j.succ - X.frame.frame.box.lower j.succ ≤ (bound : ℤ)) :
    ∀ j, (X.sourceCollarBase mesh bound).lower j ≤ X.frame.frame.box.lower j.succ ∧
      X.frame.frame.box.upper j.succ ≤ (X.sourceCollarBase mesh bound).upper j := by
  intro j
  have hb := hBound j
  have hm : (1 : ℤ) ≤ (mesh : ℤ) := Int.ofNat_le.mpr mesh.pos
  have hMul : (bound : ℤ) ≤ (bound + 3 : ℕ) * (mesh : ℤ) - mesh := by
    push_cast
    nlinarith [Int.natCast_nonneg bound]
  change X.frame.frame.box.lower j.succ - (mesh : ℤ) ≤ X.frame.frame.box.lower j.succ ∧
    X.frame.frame.box.upper j.succ ≤ X.frame.frame.box.lower j.succ - (mesh : ℤ) + (sourceCollarSide mesh bound : ℤ)
  dsimp only [sourceCollarSide]
  push_cast
  push_cast at hMul
  constructor <;> omega

theorem sourceCollarBox_disjoint_producer (X : ExteriorReceiver P M a K gap R)
    (mesh bound height : ℕ) : Disjoint (X.sourceCollarBox mesh bound height).finsetCells R.finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hn := ((X.sourceCollarBox mesh bound height).mem_finsetCells_iff u).mp hu 0
  have hr := (R.mem_finsetCells_iff u).mp hv 0
  change X.sourceCollarStart height ≤ u 0 ∧ u 0 < X.sourceCollarStart height + (height : ℤ) at hn
  rcases (X.sourceCollar_normal_geometry height).1 with hh | hh <;> omega

theorem sourceCollarBox_expansion (X : ExteriorReceiver P M a K gap R)
    (mesh bound height : ℕ) (_hAxis : X.axis = 0)
    (hR : ∀ j, R.lower j ≤ R.upper j)
    (hFrameOrder : ∀ j : Fin 2, X.frame.frame.box.lower j.succ ≤ X.frame.frame.box.upper j.succ) :
    ∀ j, (X.sourceCollarBox mesh bound height).upper j ≤
        R.upper j + ((height + sourceCollarSide mesh bound + a * M + gap : ℕ) : ℤ) ∧
      R.lower j - ((height + sourceCollarSide mesh bound + a * M + gap : ℕ) : ℤ) ≤
        (X.sourceCollarBox mesh bound height).lower j := by
  intro j
  have hS : (mesh : ℤ) ≤ (sourceCollarSide mesh bound : ℤ) := by
    exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_left mesh (by omega : 0 < bound + 3))
  have hAM : (0 : ℤ) ≤ (a : ℤ) * M := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  refine Fin.cases ?_ (fun k => ?_) j
  · have hr := hR 0
    change (X.sourceCollarStart height + (height : ℤ) ≤ _) ∧ (_ ≤ X.sourceCollarStart height)
    cases hh : X.reflected <;>
      simp only [sourceCollarStart, hh, Bool.false_eq_true, if_false, if_true] <;>
      push_cast <;> omega
  · have hf := X.frame_bounds hR k.succ
    have ho := hFrameOrder k
    have hr := hR k.succ
    change X.frame.frame.box.lower k.succ - (mesh : ℤ) + (sourceCollarSide mesh bound : ℤ) ≤ _ ∧
      _ ≤ X.frame.frame.box.lower k.succ - (mesh : ℤ)
    push_cast at hf ⊢
    omega

theorem sourceCollarBox_frame_expansion (X : ExteriorReceiver P M a K gap R)
    (mesh bound height : ℕ) (hAxis : X.axis = 0)
    (hFrameOrder : ∀ j : Fin 2, X.frame.frame.box.lower j.succ ≤ X.frame.frame.box.upper j.succ) :
    ∀ j, (X.sourceCollarBox mesh bound height).upper j ≤
        X.frame.frame.box.upper j + ((height + sourceCollarSide mesh bound : ℕ) : ℤ) ∧
      X.frame.frame.box.lower j - ((height + sourceCollarSide mesh bound : ℕ) : ℤ) ≤
        (X.sourceCollarBox mesh bound height).lower j := by
  intro j
  have hS : (mesh : ℤ) ≤ (sourceCollarSide mesh bound : ℤ) := by
    exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_left mesh (by omega : 0 < bound + 3))
  have hAM : (0 : ℤ) ≤ (a : ℤ) * M := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  refine Fin.cases ?_ (fun k => ?_) j
  · have hl := X.frame.frame.boxLower
    have hu := X.frame.frame.boxUpper
    have he := X.frame_level
    have hFA := X.frame_axis.trans hAxis
    rw [hFA] at hl hu
    simp only [hAxis] at he
    change (X.sourceCollarStart height + (height : ℤ) ≤ _) ∧ (_ ≤ X.sourceCollarStart height)
    have hs : X.frame.frame.level - (height : ℤ) ≤ X.sourceCollarStart height ∧
        X.sourceCollarStart height ≤ X.frame.frame.level := by
      dsimp only [sourceCollarStart]
      by_cases hh : X.reflected = true
      · rw [if_pos hh] at he ⊢
        rw [he]
        constructor <;> omega
      · rw [if_neg hh] at he ⊢
        rw [he]
        constructor <;> omega
    push_cast at hl hu ⊢
    omega
  · have ho := hFrameOrder k
    change X.frame.frame.box.lower k.succ - (mesh : ℤ) + (sourceCollarSide mesh bound : ℤ) ≤ _ ∧
      _ ≤ X.frame.frame.box.lower k.succ - (mesh : ℤ)
    push_cast
    omega

end ContinuousRectangleTilings.ExteriorReceiver
