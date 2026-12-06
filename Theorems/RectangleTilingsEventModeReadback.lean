import Theorems.RectangleTilingsActualEventTagModes

/-! The four native modes retain the original physical time interval. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- The mode determines exactly which of the original two endpoints
is an event of this band. A parked end may coincide with a band cut. -/
theorem eventMode_literalInterval {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (p : ι) (hp : p ∈ S) (hLen : 0 < len p)
    (hLo : start < level p + (len p : ℤ)) (hHi : level p < top) :
    match eventMode S level len start top p with
    | .startingParked => start < level p ∧ level p < top ∧ top ≤ level p + (len p : ℤ)
    | .ending => level p ≤ start ∧ start < level p + (len p : ℤ) ∧ level p + (len p : ℤ) < top
    | .startAndEnd => start < level p ∧ level p + (len p : ℤ) < top
    | .parked => level p ≤ start ∧ top ≤ level p + (len p : ℤ) := by
  classical
  by_cases hs : (p, false) ∈ tags S level len start top
  · by_cases he : (p, true) ∈ tags S level len start top
    · have h1 := mem_tags.mp hs
      have h2 := mem_tags.mp he
      simpa [eventMode, hs, he, height] using And.intro h1.2.2.1 h2.2.2.2
    · have h1 := mem_tags.mp hs
      have h2 : top ≤ level p + (len p : ℤ) := by
        by_contra! h
        exact he (mem_tags.mpr ⟨hp, hLen, by simpa [height] using hLo, by simpa [height] using h⟩)
      simpa [eventMode, hs, he, height] using And.intro h1.2.2.1 (And.intro h1.2.2.2 h2)
  · have h1 : level p ≤ start := by
      by_contra! h
      exact hs (mem_tags.mpr ⟨hp, hLen, by simpa [height] using h, by simpa [height] using hHi⟩)
    by_cases he : (p, true) ∈ tags S level len start top
    · have h2 := mem_tags.mp he
      simpa [eventMode, hs, he, height] using And.intro h1 h2.2.2
    · have h2 : top ≤ level p + (len p : ℤ) := by
        by_contra! h
        exact he (mem_tags.mpr ⟨hp, hLen, by simpa [height] using hLo, by simpa [height] using h⟩)
      simpa [eventMode, hs, he] using And.intro h1 h2

end ContinuousRectangleTilings.LiteralCohortTags
