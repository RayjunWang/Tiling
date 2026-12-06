import Theorems.RectangleTilingsProtectedActualLookahead
import Theorems.RectangleTilingsCapForeignRunGeometry

/-! Native lookahead enclosures for regular guards and whole run reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000

namespace ContinuousRectangleTilings

structure CapLookaheadExtent (M : ℕ+) (A F guard E : HalfOpenLatticeBox 3)
    (width margin reach : ℕ) : Prop where
  contains : guard.IsNestedIn E
  nested : E.IsNestedIn A
  wide : ∀ j, (width : ℤ) ≤ E.upper j - E.lower j
  period : ∃ i j : Fin 3, i ≠ j ∧ (M : ℤ) ∣ E.upper i - E.lower i ∧ (M : ℤ) ∣ E.upper j - E.lower j
  nonspanning : ProjectedRodExterior.NonspanningTwo A E
  wall : ∀ j,
    (E.lower j = A.lower j ∨ (margin : ℤ) ≤ E.lower j - A.lower j) ∧
    (E.upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - E.upper j)
  growth : ∀ j, F.lower j - E.lower j ≤ (reach : ℤ) ∧ E.upper j - F.upper j ≤ (reach : ℤ)
  guardClear : ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn A → (∀ j, Q.lower j < Q.upper j) →
    Q.SeparatedBy E 0 → Q.SeparatedBy guard (width : ℤ)

theorem CapLookaheadExtent.enlargeReach {M : ℕ+} {A F guard E : HalfOpenLatticeBox 3}
    {width margin lo hi : ℕ} (h : CapLookaheadExtent M A F guard E width margin lo) (hh : lo ≤ hi) :
    CapLookaheadExtent M A F guard E width margin hi :=
  { h with growth := fun j =>
      ⟨(h.growth j).1.trans (Int.ofNat_le.mpr hh), (h.growth j).2.trans (Int.ofNat_le.mpr hh)⟩ }

theorem exists_regular_capLookaheadExtent
    (M : ℕ+) (A F guard : HalfOpenLatticeBox 3) (width margin reach bound : ℕ)
    (hF : F.IsNestedIn A) (hGuard : guard.IsNestedIn A)
    (hGrow : ∀ j, F.lower j - guard.lower j ≤ (reach : ℤ) ∧ guard.upper j - F.upper j ≤ (reach : ℤ))
    (hWidth : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, ((bound + 2 * (reach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j)
    (hWall : ∀ j,
      (F.lower j = A.lower j ∨ ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤ A.upper j - F.upper j)) :
    ∃ E, CapLookaheadExtent M A F guard E width margin (bound + 2 * (reach + width) + (M : ℕ)) := by
  have room (j : Fin 3) : (bound : ℤ) < A.upper j - A.lower j := by
    have hh := hRoom j
    push_cast at hh
    omega
  obtain ⟨E, hgE, hEA, hPeriod, hWide, hWall, hg, hProtect⟩ :=
    exists_periodic_capLookahead_of_actual_guard A F guard M reach width margin bound hF hGuard hGrow
      hWidth room hWall
  have hNonspan := ProjectedRodExterior.nonspanning_two_of_short_sides A E 0 _ hEA
    (fun j _ => (hWide j).2) hRoom
  refine ⟨E, ⟨hgE, hEA, ?_, ⟨0, 1, by decide, hPeriod _, hPeriod _⟩, hNonspan, hWall, hg, hProtect⟩⟩
  intro j
  have hh := (hWide j).1
  push_cast at hh
  omega

theorem exists_run_capLookaheadExtent
    {A B V : HalfOpenLatticeBox 4} {movie axis : Fin 4}
    {bottom top expansion : ℕ} {band : EventInterval}
    (S : ScheduledRunReserve A B V movie axis bottom top expansion band)
    (hAxis : axis ≠ movie) (M : ℕ+) (width margin g0 B0 G : ℕ)
    (hPeriod : (M : ℕ) ∣ width)
    (hVPeriod : ∀ j ≠ movie, (M : ℤ) ∣ V.upper j - V.lower j)
    (hB : DirectionalHoleAdmissible A B movie M g0 B0 G (.baseRun axis hAxis))
    (hG : width + margin + expansion ≤ G)
    (hRoom : ∀ j ≠ movie, ((expansion + 2 * (width + margin) : ℕ) : ℤ) < A.upper j - A.lower j) :
    ∃ E, CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox B movie)
      (projectedLatticeBox V movie) E width margin (expansion + width + margin) := by
  obtain ⟨normal, hNormal⟩ := Fin.exists_succAbove_eq hAxis
  let base := projectedLatticeBox A movie
  let R := projectedLatticeBox V movie
  let F := projectedLatticeBox B movie
  have hShort {j : Fin 3} (hj : j ≠ normal) : movie.succAbove j ≠ axis :=
    fun he => hj (Fin.succAbove_right_injective (he.trans hNormal.symm))
  have hFace (j : Fin 3) :
      let need : ℤ := ((if j = normal then 0 else width + margin : ℕ) : ℤ)
      (R.lower j = base.lower j ∨ need ≤ R.lower j - base.lower j) ∧
        (R.upper j = base.upper j ∨ need ≤ base.upper j - R.upper j) := by
    by_cases he : j = normal
    · have h := S.projected_nested j
      change base.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ base.upper j at h
      simpa [he] using And.intro (Or.inr (show 0 ≤ R.lower j - base.lower j by omega) :
        R.lower j = base.lower j ∨ 0 ≤ R.lower j - base.lower j)
        (Or.inr (show 0 ≤ base.upper j - R.upper j by omega) :
          R.upper j = base.upper j ∨ 0 ≤ base.upper j - R.upper j)
    · simpa only [he, if_false] using S.projected_short_axis_gaps hAxis hB hG j (hShort he)
  obtain ⟨E, hRE, hEA, hEPeriod, _, hPad, hGrowth, hWall⟩ := exists_runCapCollarBox base R normal M 0
    width margin (Nat.zero_le _) hPeriod S.projected_nested
    (fun j => hVPeriod (movie.succAbove j) (Fin.succAbove_ne _ _)) (fun j => (hFace j).1)
    (fun j => (hFace j).2)
  have hWide (j : Fin 3) : (width : ℤ) ≤ base.upper j - base.lower j := by
    have hh := hRoom (movie.succAbove j) (Fin.succAbove_ne _ _)
    change _ < base.upper j - base.lower j at hh
    push_cast at hh
    omega
  have hNonspan : ProjectedRodExterior.NonspanningTwo base E :=
    runCapEnclosure_nonspanning_two base R E normal expansion (width + margin) hEA
      (fun j hj => S.transverse_width _ (Fin.succAbove_ne _ _) (hShort hj)) hGrowth
      (fun j => hRoom (movie.succAbove j) (Fin.succAbove_ne _ _))
  have hGrowth' (j : Fin 3) : F.lower j - E.lower j ≤ ((expansion + width + margin : ℕ) : ℤ) ∧
      E.upper j - F.upper j ≤ ((expansion + width + margin : ℕ) : ℤ) := by
    have h := hGrowth j
    have hh := S.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
    change F.lower j - R.lower j ≤ (expansion : ℤ) ∧ R.upper j - F.upper j ≤ (expansion : ℤ) at hh
    push_cast at h ⊢
    exact ⟨by omega, by omega⟩
  have hIndices : normal.succAbove (0 : Fin 2) ≠ normal.succAbove (1 : Fin 2) := by
    intro he
    have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
    cases hh
  refine ⟨E, ⟨hRE, hEA, runCapCollar_width width hWide hRE hPad,
    ⟨_, _, hIndices, hEPeriod _ (Fin.succAbove_ne _ _), hEPeriod _ (Fin.succAbove_ne _ _)⟩,
    hNonspan, hWall, hGrowth', ?_⟩⟩
  intro Q hQ hPos hSep
  exact hSep.protected_runCapCollar hQ hPos hPad

end ContinuousRectangleTilings
