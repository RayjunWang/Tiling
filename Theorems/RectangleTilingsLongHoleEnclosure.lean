import Theorems.RectangleTilingsCapLookaheadBox
import Theorems.RectangleTilingsUniformLongHoleWrapper

/-! Fit a base run in a literal event band with all-period base enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

/-- A projected wrapper preserves the two actual transverse boundary
contacts and takes its movie faces at the prescribed period cuts. -/
theorem exists_periodic_longHoleEnclosure
    (ambient physical : HalfOpenLatticeBox 3) (movie : Fin 3) (M : ℕ+)
    (padding margin bound : ℕ) (start finish : ℤ)
    (hPhysical : physical.IsNestedIn ambient)
    (hBound : ∀ j, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hWide : ∀ j, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (physical.lower j = ambient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j))
    (hTimeLower : ambient.lower movie ≤ start ∧
      (start = physical.lower movie ∨ start + (padding : ℤ) ≤ physical.lower movie))
    (hTimeUpper : physical.upper movie + (padding : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie) :
    ∃ E : HalfOpenLatticeBox 3,
      E.IsNestedIn ambient ∧ physical.IsNestedIn E ∧
      E.lower movie = start ∧ E.upper movie = finish ∧
      (∀ j ≠ movie, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ movie, E.upper j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j = E.lower j ∨ (padding : ℤ) ≤ physical.lower j - E.lower j) ∧
        (physical.upper j = E.upper j ∨ (padding : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, (padding : ℤ) ≤ (physical.lower j - E.lower j) + (E.upper j - physical.upper j)) := by
  obtain ⟨B, hB, hNested, hPeriod, hWidth, hOuter⟩ :=
    exists_periodic_lookaheadBox ambient physical M padding margin bound hPhysical hBound hWide hGap
  let E := B.axisSlab movie start finish
  have hLow : E.lower movie = start := Function.update_self _ _ _
  have hUp : E.upper movie = finish := Function.update_self _ _ _
  have hEnds (j : Fin 3) (hj : j ≠ movie) : E.lower j = B.lower j ∧ E.upper j = B.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hPad (j : Fin 3) :
      (physical.lower j = B.lower j ∨ (padding : ℤ) ≤ physical.lower j - B.lower j) ∧
      (physical.upper j = B.upper j ∨ (padding : ℤ) ≤ B.upper j - physical.upper j) := by
    have ht := hOuter j
    have hs := hB j
    constructor
    · rcases ht.1 with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Or.inl (h₂.trans h₁.symm)
      · have hs' : physical.lower j - (padding : ℤ) ≥ B.lower j := by
          simpa only [ambientColumnCollar, if_neg h₁] using hs.1
        exact Or.inr (by omega)
    · rcases ht.2 with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Or.inl (h₂.trans h₁.symm)
      · have hs' : physical.upper j + (padding : ℤ) ≤ B.upper j := by
          simpa only [ambientColumnCollar, if_neg h₁] using hs.2.2
        exact Or.inr (by omega)
  have hTime : physical.lower movie ≥ start ∧ physical.upper movie ≤ finish := by
    have h₁ := hTimeLower.2
    have h₂ := hTimeUpper.1
    omega
  have hN : physical.IsNestedIn E := by
    intro j
    rcases eq_or_ne j movie with hSelf | h
    · subst j
      simpa only [hLow, hUp] using And.intro hTime.1 (And.intro (hPhysical movie).2.1 hTime.2)
    · obtain ⟨hl, hu⟩ := hEnds j h
      obtain ⟨h₁, h₂⟩ := hPad j
      exact ⟨by omega, (hPhysical j).2.1, by omega⟩
  refine ⟨E, ?_, hN, hLow, hUp, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases eq_or_ne j movie with hSelf | h
    · subst j
      rw [hLow, hUp]
      exact ⟨hTimeLower.1, hTime.1.trans ((hPhysical movie).2.1.trans hTime.2), hTimeUpper.2⟩
    · obtain ⟨hl, hu⟩ := hEnds j h
      rw [hl, hu]
      exact hNested j
  · intro j hj
    rw [(hEnds j hj).1, (hEnds j hj).2]
    exact hPeriod j
  · intro j hj
    rw [(hEnds j hj).1, (hEnds j hj).2]
    exact hWidth j
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hLow, hUp]
      refine ⟨hTimeLower.2.imp Eq.symm (fun h => by omega), Or.inr ?_⟩
      have h := hTimeUpper.1
      omega
    · rw [(hEnds j hj).1, (hEnds j hj).2]
      exact hPad j
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hLow, hUp]
      have h₁ := hTime.1
      have h₂ := hTimeUpper.1
      omega
    · obtain ⟨hl, hu⟩ := hEnds j hj
      have hC := hB j
      have hAe := hPhysical j
      have hSm := hBound j
      have hWide' := hWide j
      by_cases hL : physical.lower j = ambient.lower j
      · have hU : physical.upper j ≠ ambient.upper j := by
          intro hh
          omega
        have hu' : physical.upper j + (padding : ℤ) ≤ B.upper j := by
          simpa only [ambientColumnCollar, if_neg hU] using hC.2.2
        have hF := (hN j).1
        omega
      · have hl' : B.lower j ≤ physical.lower j - (padding : ℤ) := by
          simpa only [ambientColumnCollar, if_neg hL] using hC.1
        have hF := (hN j).2.2
        omega

/-- The horizontal isolation can be enlarged after the physical
movie margins have been fixed. The literal movie cuts remain unchanged. -/
theorem exists_longHoleEnclosure_separate_padding
    (ambient physical : HalfOpenLatticeBox 3) (movie : Fin 3) (M : ℕ+)
    (basePadding moviePadding margin bound : ℕ) (start finish : ℤ)
    (hPhysical : physical.IsNestedIn ambient)
    (hBound : ∀ j, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hWide : ∀ j ≠ movie, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j ≠ movie,
      (physical.lower j = ambient.lower j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j))
    (hLower : ambient.lower movie ≤ start ∧
      (start = physical.lower movie ∨ start + (moviePadding : ℤ) ≤ physical.lower movie))
    (hUpper : physical.upper movie + (moviePadding : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie) :
    ∃ E : HalfOpenLatticeBox 3,
      let pad j := if j = movie then moviePadding else basePadding
      E.IsNestedIn ambient ∧ physical.IsNestedIn E ∧
      E.lower movie = start ∧ E.upper movie = finish ∧
      (∀ j ≠ movie, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ movie, E.upper j - E.lower j ≤ ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j = E.lower j ∨ (pad j : ℤ) ≤ physical.lower j - E.lower j) ∧
        (physical.upper j = E.upper j ∨ (pad j : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, (pad j : ℤ) ≤ (physical.lower j - E.lower j) + (E.upper j - physical.upper j)) := by
  let reach : ℤ := (basePadding : ℤ) + (M : ℤ) + (margin : ℤ) + (bound : ℤ) + 1
  let A := ambient.axisSlab movie (physical.lower movie - reach) (physical.upper movie + reach)
  have hAlo : A.lower movie = physical.lower movie - reach := Function.update_self _ _ _
  have hAhi : A.upper movie = physical.upper movie + reach := Function.update_self _ _ _
  have hAFar (j : Fin 3) (hj : j ≠ movie) : A.lower j = ambient.lower j ∧ A.upper j = ambient.upper j := by
    simp only [A, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hReach : (basePadding : ℤ) + (M : ℤ) + (margin : ℤ) ≤ reach := by dsimp only [reach]; omega
  have hReach' : (bound : ℤ) < reach := by dsimp only [reach]; omega
  have hPhy : physical.IsNestedIn A := by
    intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hAlo, hAhi]
      exact ⟨by omega, (hPhysical movie).2.1, by omega⟩
    · rw [(hAFar j hj).1, (hAFar j hj).2]
      exact hPhysical j
  have hBig (j : Fin 3) : (bound : ℤ) < A.upper j - A.lower j := by
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hAlo, hAhi]
      have h := (hPhysical movie).2.1
      omega
    · rw [(hAFar j hj).1, (hAFar j hj).2]
      exact hWide j hj
  have hMargin (j : Fin 3) :
      (physical.lower j = A.lower j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - A.lower j) ∧
      (physical.upper j = A.upper j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        A.upper j - physical.upper j) := by
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hAlo, hAhi]
      push_cast
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · rw [(hAFar j hj).1, (hAFar j hj).2]
      exact hGap j hj
  obtain ⟨E₀, hE₀, hP₀, _, _, hPer, hWidth, hBuffer, hRoom⟩ :=
    exists_periodic_longHoleEnclosure A physical movie M basePadding margin bound
      (physical.lower movie) (physical.upper movie + (basePadding : ℤ)) hPhy hBound hBig hMargin
      ⟨(hPhy movie).1, Or.inl rfl⟩ ⟨le_rfl, by rw [hAhi]; omega⟩
  let E := E₀.axisSlab movie start finish
  have hLo : E.lower movie = start := Function.update_self _ _ _
  have hHi : E.upper movie = finish := Function.update_self _ _ _
  have hSame (j : Fin 3) (hj : j ≠ movie) : E.lower j = E₀.lower j ∧ E.upper j = E₀.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hl : start ≤ physical.lower movie := by have h := hLower.2; omega
  have hu : physical.upper movie ≤ finish := by have h := hUpper.1; omega
  refine ⟨E, ?_, ?_, hLo, hHi, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hLo, hHi]
      exact ⟨hLower.1, hl.trans ((hPhysical movie).2.1.trans hu), hUpper.2⟩
    · rw [(hSame j hj).1, (hSame j hj).2, ← (hAFar j hj).1, ← (hAFar j hj).2]
      exact hE₀ j
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hLo, hHi]
      exact ⟨hl, (hPhysical movie).2.1, hu⟩
    · rw [(hSame j hj).1, (hSame j hj).2]
      exact hP₀ j
  · intro j hj
    rw [(hSame j hj).1, (hSame j hj).2]
    exact hPer j hj
  · intro j hj
    rw [(hSame j hj).1, (hSame j hj).2]
    exact hWidth j hj
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      simp only [hLo, hHi, if_pos rfl, if_true]
      exact ⟨hLower.2.imp Eq.symm (fun h => by omega), Or.inr (by have h := hUpper.1; omega)⟩
    · dsimp only
      rw [(hSame j hj).1, (hSame j hj).2, if_neg hj]
      exact hBuffer j
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      simp only [hLo, hHi, if_pos rfl, if_true]
      have h := hUpper.1
      omega
    · dsimp only
      rw [(hSame j hj).1, (hSame j hj).2, if_neg hj]
      exact hRoom j

end ContinuousRectangleTilings
