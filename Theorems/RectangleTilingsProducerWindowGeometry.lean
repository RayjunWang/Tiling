import Theorems.RectangleTilingsProducerCollarGeometry

/-! Source geometry uses an actual positive host window. It remains valid
when the outgoing charge is zero and the packet frame has no live cells. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

def producerWindowBase (W : HalfOpenLatticeBox 2) (mesh bound : ℕ) : HalfOpenLatticeBox 2 :=
  SparseDetours.square (ExteriorReceiver.sourceCollarSide mesh bound) (fun j => W.lower j - (mesh : ℤ))

def producerWindowSeed {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (W : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 3 :=
  let face := if X.reflected then R.lower 0 else R.upper 0
  tailPrismBox (face - ((a * M + gap : ℕ) : ℤ)) (2 * (a * M + gap)) W

theorem producerWindowBase_width (W : HalfOpenLatticeBox 2) (mesh bound : ℕ) (j : Fin 2) :
    (producerWindowBase W mesh bound).upper j - (producerWindowBase W mesh bound).lower j =
      (ExteriorReceiver.sourceCollarSide mesh bound : ℤ) := by
  simp [producerWindowBase, SparseDetours.square]

theorem producerWindowBase_periodic (W : HalfOpenLatticeBox 2) (mesh bound : ℕ) (j : Fin 2) :
    (mesh : ℤ) ∣ (producerWindowBase W mesh bound).upper j - (producerWindowBase W mesh bound).lower j := by
  rw [producerWindowBase_width]
  exact Int.natCast_dvd_natCast.mpr (dvd_mul_left mesh (bound + 3))

theorem producerWindowBase_fat (W : HalfOpenLatticeBox 2) (mesh bound : ℕ) (j : Fin 2) :
    (mesh : ℤ) ≤ (producerWindowBase W mesh bound).upper j - (producerWindowBase W mesh bound).lower j := by
  rw [producerWindowBase_width]
  exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_left mesh (by omega : 0 < bound + 3))

theorem producerWindowBase_covers (W : HalfOpenLatticeBox 2) (mesh : ℕ+) (bound : ℕ)
    (hBound : ∀ j, W.upper j - W.lower j ≤ (bound : ℤ)) :
    ∀ j, (producerWindowBase W mesh bound).lower j ≤ W.lower j ∧
      W.upper j ≤ (producerWindowBase W mesh bound).upper j := by
  intro j
  have hb := hBound j
  have hm : (1 : ℤ) ≤ (mesh : ℤ) := Int.ofNat_le.mpr mesh.pos
  have hMul : (bound : ℤ) ≤ (bound + 3 : ℕ) * (mesh : ℤ) - mesh := by
    push_cast
    nlinarith [Int.natCast_nonneg bound]
  change W.lower j - (mesh : ℤ) ≤ W.lower j ∧
    W.upper j ≤ W.lower j - (mesh : ℤ) + (ExteriorReceiver.sourceCollarSide mesh bound : ℤ)
  dsimp only [ExteriorReceiver.sourceCollarSide]
  push_cast
  push_cast at hMul
  constructor <;> omega

theorem producerWindow_source_expansion {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (W : HalfOpenLatticeBox 2)
    (mesh bound height : ℕ) (hOrder : ∀ j, W.lower j ≤ W.upper j) :
    ∀ j, (tailPrismBox (X.sourceCollarStart height) height (producerWindowBase W mesh bound)).upper j ≤
        (producerWindowSeed X W).upper j + ((height + ExteriorReceiver.sourceCollarSide mesh bound : ℕ) : ℤ) ∧
      (producerWindowSeed X W).lower j - ((height + ExteriorReceiver.sourceCollarSide mesh bound : ℕ) : ℤ) ≤
        (tailPrismBox (X.sourceCollarStart height) height (producerWindowBase W mesh bound)).lower j := by
  intro j
  have hS : (mesh : ℤ) ≤ (ExteriorReceiver.sourceCollarSide mesh bound : ℤ) := by
    exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_left mesh (by omega : 0 < bound + 3))
  have hAM : (0 : ℤ) ≤ (a : ℤ) * M := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [producerWindowSeed, tailPrismBox, Fin.cons_zero]
    unfold ExteriorReceiver.sourceCollarStart
    by_cases hh : X.reflected = true
    · simp only [if_pos hh]
      push_cast
      omega
    · simp only [if_neg hh]
      push_cast
      omega
  · have ho := hOrder k
    change W.lower k - (mesh : ℤ) + (ExteriorReceiver.sourceCollarSide mesh bound : ℤ) ≤ _ ∧
      _ ≤ W.lower k - (mesh : ℤ)
    simp only [producerWindowSeed, tailPrismBox, Fin.cons_succ]
    push_cast
    omega

end ContinuousRectangleTilings
