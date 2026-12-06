import Theorems.RectangleTilingsStationaryMovieInterval

/-! Physical geometry shared by every hole meeting a short event band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- In a band shorter than the physical separation, the original
separating coordinate is transverse to the movie. The bound stays
valid for the band together with its adjoining outer cap. -/
theorem HalfOpenLatticeBox.SeparatedBy.projected_of_shortMovieBand
    {B C : HalfOpenLatticeBox 4} {gap : ℤ} (hSep : B.SeparatedBy C gap)
    (movie : Fin 4) (lo hi b c : ℤ) (hWidth : hi - lo ≤ gap)
    (hb : lo ≤ b ∧ b < hi ∧ B.lower movie ≤ b ∧ b < B.upper movie)
    (hc : lo ≤ c ∧ c < hi ∧ C.lower movie ≤ c ∧ c < C.upper movie) :
    (projectedLatticeBox B movie).SeparatedBy (projectedLatticeBox C movie) gap := by
  obtain ⟨j, hj⟩ := hSep
  obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
  · subst j
    rcases hj with h | h <;> omega
  · exact ⟨k, hj⟩

/-- Bounded complete workspaces with a controlled endpoint expansion
retain a prescribed gap in the original separating coordinate. -/
theorem HalfOpenLatticeBox.SeparatedBy.expanded_both {d : ℕ}
    {A B E F : HalfOpenLatticeBox d} {left right gap : ℤ}
    (hSep : A.SeparatedBy B (gap + left + right))
    (hA : ∀ j, A.lower j - E.lower j ≤ left ∧ E.upper j - A.upper j ≤ left)
    (hB : ∀ j, B.lower j - F.lower j ≤ right ∧ F.upper j - B.upper j ≤ right) :
    E.SeparatedBy F gap := by
  obtain ⟨j, hj⟩ := hSep
  have h₁ := hA j
  have h₂ := hB j
  refine ⟨j, ?_⟩
  rcases hj with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings
