import Theorems.RectangleTilingsCentralForeignChart
import Theorems.RectangleTilingsCapRunReadback

/-! Actual projected geometry of cap-attached scheduled run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem ProjectedRodExterior.nonspanning_two_of_short_sides
    (ambient inner : HalfOpenLatticeBox 3) (normal : Fin 3) (bound : ℤ)
    (hNest : inner.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ bound)
    (hAmbient : ∀ j, bound < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient inner := by
  have hGap (j : Fin 3) (hj : j ≠ normal) :
      ambient.lower j < inner.lower j ∨ inner.upper j < ambient.upper j := by
    have hn := hNest j
    have hs := hShort j hj
    have ha := hAmbient j
    omega
  refine ⟨normal.succAbove (0 : Fin 2), normal.succAbove (1 : Fin 2), ?_,
    hGap _ (Fin.succAbove_ne _ _), hGap _ (Fin.succAbove_ne _ _)⟩
  intro he
  have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
  cases hh

/-- The actual late outer run enclosure remains nonspanning when its
two short sides grow by the stated physical reach. Its normal length
is unrestricted, including when it absorbs a small gap to a wall. -/
theorem runCapEnclosure_nonspanning_two (ambient inner outer : HalfOpenLatticeBox 3)
    (normal : Fin 3) (bound reach : ℕ) (hNest : outer.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ (bound : ℤ))
    (hGrow : ∀ j, inner.lower j - outer.lower j ≤ (reach : ℤ) ∧
      outer.upper j - inner.upper j ≤ (reach : ℤ))
    (hAmbient : ∀ j, ((bound + 2 * reach : ℕ) : ℤ) < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient outer := by
  apply ProjectedRodExterior.nonspanning_two_of_short_sides ambient outer normal
    ((bound + 2 * reach : ℕ) : ℤ) hNest
  · intro j hj
    have hs := hShort j hj
    have hg := hGrow j
    push_cast
    omega
  · exact hAmbient

namespace ScheduledRunReserve

variable {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {bottom top expansion : ℕ} {band : EventInterval}

theorem projected_nested (R : ScheduledRunReserve A B W movie normal bottom top expansion band) :
    (projectedLatticeBox W movie).IsNestedIn (projectedLatticeBox A movie) :=
  fun j => R.in_ambient (movie.succAbove j)

/-- Arbitrarily long run wrappers are nonspanning in two genuine short
directions. No bound is imposed on the designated normal side. -/
theorem projected_nonspanning_two
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band) (hne : normal ≠ movie)
    (hAmbient : ∀ j : Fin 3, (expansion : ℤ) <
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    ProjectedRodExterior.NonspanningTwo (projectedLatticeBox A movie) (projectedLatticeBox W movie) := by
  obtain ⟨n, hn⟩ := Fin.exists_succAbove_eq hne
  have hGap (j : Fin 3) (hj : j ≠ n) :
      (projectedLatticeBox A movie).lower j < (projectedLatticeBox W movie).lower j ∨
        (projectedLatticeBox W movie).upper j < (projectedLatticeBox A movie).upper j := by
    have hn' : movie.succAbove j ≠ normal := fun he => hj (Fin.succAbove_right_injective (he.trans hn.symm))
    have hBound := R.transverse_width (movie.succAbove j) (Fin.succAbove_ne _ _) hn'
    have hNest := R.projected_nested j
    have hWide := hAmbient j
    change (W.upper (movie.succAbove j) - W.lower (movie.succAbove j) ≤ (expansion : ℤ)) at hBound
    change A.lower (movie.succAbove j) ≤ W.lower (movie.succAbove j) ∧
      W.lower (movie.succAbove j) ≤ W.upper (movie.succAbove j) ∧
      W.upper (movie.succAbove j) ≤ A.upper (movie.succAbove j) at hNest
    change (expansion : ℤ) < A.upper (movie.succAbove j) - A.lower (movie.succAbove j) at hWide
    change A.lower (movie.succAbove j) < W.lower (movie.succAbove j) ∨
      W.upper (movie.succAbove j) < A.upper (movie.succAbove j)
    omega
  refine ⟨n.succAbove (0 : Fin 2), n.succAbove (1 : Fin 2), ?_,
    hGap _ (Fin.succAbove_ne _ _), hGap _ (Fin.succAbove_ne _ _)⟩
  intro he
  have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
  cases hh

/-- A requested short-axis gap is inherited after subtracting the
actual wrapper expansion. The long normal axis is deliberately absent
from this statement: its original fixed g0 gap is not promoted to G. -/
theorem projected_short_axis_gaps
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (hne : normal ≠ movie) {M g0 B0 G gap : ℕ}
    (hPhysical : DirectionalHoleAdmissible A B movie M g0 B0 G (.baseRun normal hne))
    (hGap : gap + expansion ≤ G) (j : Fin 3) (hj : movie.succAbove j ≠ normal) :
    ((projectedLatticeBox W movie).lower j = (projectedLatticeBox A movie).lower j ∨
      (gap : ℤ) ≤ (projectedLatticeBox W movie).lower j - (projectedLatticeBox A movie).lower j) ∧
    ((projectedLatticeBox W movie).upper j = (projectedLatticeBox A movie).upper j ∨
      (gap : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox W movie).upper j) := by
  have hRaw := hPhysical.boundary_gaps (movie.succAbove j)
  simp only [DirectionalHoleKind.requiredGap, if_neg (Fin.succAbove_ne _ _), if_neg hj] at hRaw
  have hExpansion := R.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
  have hNest := R.in_ambient (movie.succAbove j)
  have hContains := R.contains_hole (movie.succAbove j)
  have hGap' : (gap : ℤ) + (expansion : ℤ) ≤ (G : ℤ) := by exact_mod_cast hGap
  change (W.lower (movie.succAbove j) = A.lower (movie.succAbove j) ∨
      (gap : ℤ) ≤ W.lower (movie.succAbove j) - A.lower (movie.succAbove j)) ∧
    (W.upper (movie.succAbove j) = A.upper (movie.succAbove j) ∨
      (gap : ℤ) ≤ A.upper (movie.succAbove j) - W.upper (movie.succAbove j))
  constructor
  · rcases hRaw.1 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hRaw.2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end ScheduledRunReserve

end ContinuousRectangleTilings
