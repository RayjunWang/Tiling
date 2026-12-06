import Theorems.RectangleTilingsPadding
import Theorems.RectangleTilingsReindex
import Theorems.RectangleTilingsVolume

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem HasContinuousTiling.twoAxisCondition_of_planarBarObstruction
    (hbar : ∀ p q : ℕ+, Nat.Prime (p : ℕ) → Nat.Prime (q : ℕ) →
      ¬ HasContinuousTiling ({axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q} : Finset (Box 2)))
    {d : ℕ} {P : Finset (Box d)} (h : HasContinuousTiling P) :
    TwoAxisCondition P := by
  by_contra hP
  obtain ⟨i, j, p, q, hij, hp, hq, ht⟩ := orthogonalBars_of_not_twoAxisCondition h hP
  exact hbar p q hp hq (hasContinuousPlanarBars_of_orthogonalBars i j hij p q ht)

/-- Assemble the classification once the planar obstruction and the
    four-dimensional positive construction are available. -/
theorem classification_of_planarBarObstruction_and_four
    (hbar : ∀ p q : ℕ+, Nat.Prime (p : ℕ) → Nat.Prime (q : ℕ) →
      ¬ HasContinuousTiling ({axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q} : Finset (Box 2)))
    (hfour : ∀ Q : Finset (Box 4),
      Q.Nonempty → VolumeGCDOne Q → TwoAxisCondition Q → HasContinuousTiling Q)
    (d : ℕ) (hd_min : 1 ≤ d) (hd_max : d ≤ 4)
    (P : Finset (Box d)) (hP : P.Nonempty) :
    HasContinuousTiling P ↔ VolumeGCDOne P ∧ TwoAxisCondition P := by
  constructor
  · intro h
    exact ⟨h.volumeGCDOne, h.twoAxisCondition_of_planarBarObstruction hbar⟩
  · rintro ⟨hvol, htwo⟩
    exact sufficient_through_four_of_four hfour hd_min hd_max hP hvol htwo

end ContinuousRectangleTilings
