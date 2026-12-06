import Theorems.RectangleTilingsCapLookaheadBox
import Theorems.RectangleTilingsNeutralShellThree
import Theorems.RectangleTilingsPeriodicMovieClip

/-! All-period enclosures and positive shells for genuinely one-period lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

/-- Only the two short directions are rounded. The arbitrary original
normal interval is kept literally, and no normal-length bound enters
the enclosure's reach or the ambient room requirement. -/
theorem exists_periodicLaneEnclosure (ambient physical : HalfOpenLatticeBox 3)
    (normal : Fin 3) (M : ℕ+) (padding margin bound : ℕ) (hBoundPositive : 0 < bound)
    (hPhysical : physical.IsNestedIn ambient)
    (hNormalPeriod : (M : ℤ) ∣ physical.upper normal - physical.lower normal)
    (hBound : ∀ j ≠ normal, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j ≠ normal, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j ≠ normal,
      (physical.lower j = ambient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j)) :
    ∃ E : HalfOpenLatticeBox 3, physical.IsNestedIn E ∧ E.IsNestedIn ambient ∧
      E.lower normal = physical.lower normal ∧ E.upper normal = physical.upper normal ∧
      (∀ j, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ normal, E.upper j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j - E.lower j = 0 ∨ (padding : ℤ) ≤ physical.lower j - E.lower j) ∧
        (E.upper j - physical.upper j = 0 ∨ (padding : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, physical.lower j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ) ∧
        E.upper j - physical.upper j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j ≠ normal,
        (E.lower j = ambient.lower j ∨ (margin : ℤ) ≤ E.lower j - ambient.lower j) ∧
        (E.upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - E.upper j)) := by
  let reach : ℤ := (padding : ℤ) + (M : ℤ) + (margin : ℤ) + (bound : ℤ) + 1
  let proxyAmbient := ambient.axisSlab normal (-reach) (1 + reach)
  let proxyPhysical := physical.axisSlab normal 0 1
  have hASame (j : Fin 3) (hj : j ≠ normal) :
      proxyAmbient.lower j = ambient.lower j ∧ proxyAmbient.upper j = ambient.upper j := by
    simp only [proxyAmbient, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hFSame (j : Fin 3) (hj : j ≠ normal) :
      proxyPhysical.lower j = physical.lower j ∧ proxyPhysical.upper j = physical.upper j := by
    simp only [proxyPhysical, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hProxy : proxyPhysical.IsNestedIn proxyAmbient := by
    intro j
    by_cases hj : j = normal
    · subst j
      simp only [proxyAmbient, proxyPhysical, HalfOpenLatticeBox.axisSlab, Function.update_self]
      dsimp only [reach]
      constructor
      · omega
      · constructor <;> omega
    · rw [(hASame j hj).1, (hASame j hj).2, (hFSame j hj).1, (hFSame j hj).2]
      exact hPhysical j
  have hProxyBound (j : Fin 3) : proxyPhysical.upper j - proxyPhysical.lower j ≤ (bound : ℤ) := by
    by_cases hj : j = normal
    · subst j
      simp only [proxyPhysical, HalfOpenLatticeBox.axisSlab, Function.update_self, sub_zero]
      exact_mod_cast hBoundPositive
    · rw [(hFSame j hj).1, (hFSame j hj).2]
      exact hBound j hj
  have hProxyRoom (j : Fin 3) : (bound : ℤ) < proxyAmbient.upper j - proxyAmbient.lower j := by
    by_cases hj : j = normal
    · subst j
      simp only [proxyAmbient, HalfOpenLatticeBox.axisSlab, Function.update_self]
      dsimp only [reach]
      omega
    · rw [(hASame j hj).1, (hASame j hj).2]
      exact hRoom j hj
  have hProxyGap (j : Fin 3) :
      (proxyPhysical.lower j = proxyAmbient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        proxyPhysical.lower j - proxyAmbient.lower j) ∧
      (proxyPhysical.upper j = proxyAmbient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        proxyAmbient.upper j - proxyPhysical.upper j) := by
    by_cases hj : j = normal
    · subst j
      simp only [proxyAmbient, proxyPhysical, HalfOpenLatticeBox.axisSlab, Function.update_self]
      dsimp only [reach]
      push_cast
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · rw [(hASame j hj).1, (hASame j hj).2, (hFSame j hj).1, (hFSame j hj).2]
      exact hGap j hj
  obtain ⟨E₀, hCollar, hE₀, hPer, hWidth, hWall⟩ := exists_periodic_lookaheadBox
    proxyAmbient proxyPhysical M padding margin bound hProxy hProxyBound hProxyRoom hProxyGap
  have hBuffer (j : Fin 3) :
      (proxyPhysical.lower j - E₀.lower j = 0 ∨ (padding : ℤ) ≤ proxyPhysical.lower j - E₀.lower j) ∧
      (E₀.upper j - proxyPhysical.upper j = 0 ∨ (padding : ℤ) ≤ E₀.upper j - proxyPhysical.upper j) := by
    constructor
    · rcases (hWall j).1 with ⟨he, hf⟩ | ⟨hn, _⟩
      · exact Or.inl (by omega)
      · have hh := (hCollar j).1
        have hc : E₀.lower j ≤ proxyPhysical.lower j - (padding : ℤ) := by
          simpa only [ambientColumnCollar, if_neg hn] using hh
        exact Or.inr (by omega)
    · rcases (hWall j).2 with ⟨he, hf⟩ | ⟨hn, _⟩
      · exact Or.inl (by omega)
      · have hh := (hCollar j).2.2
        have hc : proxyPhysical.upper j + (padding : ℤ) ≤ E₀.upper j := by
          simpa only [ambientColumnCollar, if_neg hn] using hh
        exact Or.inr (by omega)
  let E := E₀.axisSlab normal (physical.lower normal) (physical.upper normal)
  have hSame (j : Fin 3) (hj : j ≠ normal) : E.lower j = E₀.lower j ∧ E.upper j = E₀.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hExact : E.lower normal = physical.lower normal ∧ E.upper normal = physical.upper normal := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self, and_self]
  have hInner : physical.IsNestedIn E := by
    intro j
    by_cases hj : j = normal
    · subst j
      rw [hExact.1, hExact.2]
      exact ⟨le_rfl, (hPhysical normal).2.1, le_rfl⟩
    · have hb := hBuffer j
      rw [(hFSame j hj).1, (hFSame j hj).2] at hb
      rw [(hSame j hj).1, (hSame j hj).2]
      exact ⟨by omega, (hPhysical j).2.1, by omega⟩
  refine ⟨E, hInner, ?_, hExact.1, hExact.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = normal
    · subst j
      rw [hExact.1, hExact.2]
      exact hPhysical normal
    · rw [(hSame j hj).1, (hSame j hj).2, ← (hASame j hj).1, ← (hASame j hj).2]
      exact hE₀ j
  · intro j
    by_cases hj : j = normal
    · subst j
      rw [hExact.1, hExact.2]
      exact hNormalPeriod
    · rw [(hSame j hj).1, (hSame j hj).2]
      exact hPer j
  · intro j hj
    rw [(hSame j hj).1, (hSame j hj).2]
    exact hWidth j
  · intro j
    by_cases hj : j = normal
    · subst j
      simp only [hExact.1, hExact.2, sub_self, true_or, and_self]
    · rw [(hSame j hj).1, (hSame j hj).2, ← (hFSame j hj).1, ← (hFSame j hj).2]
      exact hBuffer j
  · intro j
    by_cases hj : j = normal
    · subst j
      simp only [hExact.1, hExact.2, sub_self]
      exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    · have hn := hInner j
      have hw := hWidth j
      rw [← (hSame j hj).1, ← (hSame j hj).2] at hw
      constructor <;> omega
  · intro j hj
    have hw := hWall j
    rw [(hASame j hj).1, (hASame j hj).2] at hw
    rw [(hSame j hj).1, (hSame j hj).2]
    exact ⟨hw.1.imp And.left And.right, hw.2.imp And.left And.right⟩

/-- A parked lane has only its normal side periodic. The checked
three-dimensional neutral-shell filler handles its all-period
enclosure, and the actual periodic movie height lifts that positive
annulus without any assumed periodicity of the raw short widths. -/
theorem TwoAxisCondition.exists_positive_periodicLaneAnnulus_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (normal : Fin 3),
      inner.IsNestedIn outer → (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, inner.lower j - outer.lower j = 0 ∨ (cutoff : ℤ) ≤ inner.lower j - outer.lower j) →
      (∀ j, outer.upper j - inner.upper j = 0 ∨ (cutoff : ℤ) ≤ outer.upper j - inner.upper j) →
      ((M : ℤ) ∣ inner.upper normal - inner.lower normal) →
      (∀ j ≠ normal, (M : ℤ) ∣ outer.upper j - outer.lower j) →
      ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
        FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)) := by
  have hProjected (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  obtain ⟨cutoff, fill⟩ := (hP.deleteAxisPalette movie).exists_neutral_shell_threshold_three (M : ℕ) hProjected
  refine ⟨cutoff, ?_⟩
  intro outer inner normal hNested hInner hLow hHigh hIPer hOPer start height hPeriod
  have hOuter (j : Fin 3) : (cutoff : ℤ) ≤ outer.upper j - outer.lower j := by
    have hn := hNested j
    have hi := hInner j
    omega
  have hShell := fill outer inner hNested hOuter hInner hLow hHigh
    ⟨normal, normal.succAbove (0 : Fin 2), (Fin.succAbove_ne _ _).symm, hIPer,
      hOPer _ (Fin.succAbove_ne _ _)⟩
  exact hShell.extruded movie start height (fun R hR => (hM R hR movie).trans hPeriod)

end ContinuousRectangleTilings
