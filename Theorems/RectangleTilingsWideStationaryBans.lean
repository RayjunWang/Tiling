import Theorems.RectangleTilingsProtectedLeadPlacement
import Theorems.RectangleTilingsEventNativeMeshes

/-! Coarse stationary obstacle labels registered in the actual fine selector. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def widenedCoarseBans (enlargement : ℕ) (banned : Fin 3 → Finset ℤ) (j : Fin 3) : Finset ℤ :=
  (banned j).image (wideNativeFineLabel enlargement)

theorem widenedCoarseBans_card_le (enlargement : ℕ) (banned : Fin 3 → Finset ℤ) (j : Fin 3) :
    (widenedCoarseBans enlargement banned j).card ≤ (banned j).card := Finset.card_image_le

/-- Exact readback from the selected fine label to the requested
coarse label. This permits stationary obstacle exclusions to be
enforced before either wide room is selected. -/
theorem wideNativeLabel_avoids_coarseBan (enlargement : ℕ) (banned : Fin 3 → Finset ℤ)
    (fine coarse : Site 3) (j : Fin 3)
    (hLabel : fine j = wideNativeFineLabel enlargement (coarse j))
    (hAvoid : fine j ∉ widenedCoarseBans enlargement banned j) :
    coarse j ∉ banned j := by
  intro h
  apply hAvoid
  rw [hLabel]
  exact Finset.mem_image_of_mem _ h

theorem wideStationaryFineBans_card_le {ρ : Type}
    (S : Finset ρ) (R : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (T enlargement width : ℕ)
    (hShort : ∀ p ∈ S, ∀ j ≠ long p, (R p).upper j - (R p).lower j ≤ (width : ℤ))
    (j : Fin 3) :
    (widenedCoarseBans enlargement (stationaryLeadBans S R long (wideNativeGridScale T enlargement)) j).card ≤
      S.card * width :=
  (widenedCoarseBans_card_le _ _ _).trans (stationaryLeadBans_card _ _ _ _ _ hShort _)

end ContinuousRectangleTilings
