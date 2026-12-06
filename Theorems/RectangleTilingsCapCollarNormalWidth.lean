import Theorems.RectangleTilingsCapCollarNormalMargins

/-! Every available annular face has the literal chosen collar width. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open StationaryColumnCollar

theorem CapCollarPrimitives.normal_width_of_ambientColumnCollar
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {start : ℤ} {height width : ℕ}
    {radius space : ℤ} {A F : HalfOpenLatticeBox 3}
    (S : CapCollarPrimitives P M movie start height radius space (ambientColumnCollar A F width) F)
    (p : Fin S.count) :
    (S.box p).upper (S.normal p) - (S.box p).lower (S.normal p) = (width : ℤ) := by
  let j := S.normal p
  have hp := S.normal_pos p
  have h := S.normal_bounds p
  change (S.box p).lower j = (annularGridInterval (ambientColumnCollar A F width) F j (some (S.side p))).1 ∧
    (S.box p).upper j = (annularGridInterval (ambientColumnCollar A F width) F j (some (S.side p))).2 at h
  change (S.box p).upper j - (S.box p).lower j = _
  change (S.box p).lower j < (S.box p).upper j at hp
  rw [h.1, h.2] at hp ⊢
  cases hs : S.side p
  · simp only [hs, annularGridInterval, ambientColumnCollar] at hp ⊢
    by_cases h : F.lower j = A.lower j
    · simp only [if_pos h] at hp
      omega
    · rw [if_neg h]
      omega
  · simp only [hs, annularGridInterval, ambientColumnCollar] at hp ⊢
    by_cases h : F.upper j = A.upper j
    · simp only [if_pos h] at hp
      omega
    · rw [if_neg h]
      omega

end ContinuousRectangleTilings
