import Theorems.RectangleTilingsLiteralMoviePortsUnion

/-! A grouped port family keeps every original normal, width, and separation. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

theorem biUnion_protection {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {κ : Type} [Fintype κ] (U : κ → Finset (Site 4))
    (S : ∀ c, LiteralMoviePorts M movie face upper bound forward (U c))
    (hSep : Pairwise fun c d => Disjoint (U c) (U d)) (width guard : ℤ)
    (hWidth : ∀ c t j, j ≠ (S c).normal t → width ≤ ((S c).box t).upper j - ((S c).box t).lower j)
    (hGuard : Pairwise fun p q : Σ c, Fin (S c).count =>
      (projectedLatticeBox ((S p.1).box p.2) movie).SeparatedBy
        (projectedLatticeBox ((S q.1).box q.2) movie) guard) :
    let R := biUnion U S hSep
    (∀ t j, j ≠ R.normal t → width ≤ (R.box t).upper j - (R.box t).lower j) ∧
      Pairwise (fun p q => (projectedLatticeBox (R.box p) movie).SeparatedBy
        (projectedLatticeBox (R.box q) movie) guard) := by
  classical
  intro R
  let ι := Σ c : κ, Fin (S c).count
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hBox (t : Fin R.count) : R.box t = (S (e t).1).box (e t).2 := rfl
  have hNormal (t : Fin R.count) : R.normal t = (S (e t).1).normal (e t).2 := rfl
  refine ⟨?_, ?_⟩
  · intro t j hj
    rw [hNormal] at hj
    rw [hBox]
    exact hWidth (e t).1 (e t).2 j hj
  · intro p q hne
    rw [hBox, hBox]
    exact hGuard (fun h => hne (e.injective h))

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
