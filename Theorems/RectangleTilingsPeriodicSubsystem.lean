import Theorems.RectangleTilingsPeriodicPainting
import Theorems.RectangleTilingsPaintingSeparation
import Theorems.RectangleTilingsStageFactor

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- A continuous tiling yields a strongly irreducible tiling subshift that
contains a point of each sufficiently large common lattice period. -/
theorem HasContinuousTiling.exists_stronglyIrreducible_periodic_subshift
    {d : ℕ} {P : Finset (Box d)} (h : HasContinuousTiling P) :
    ∃ N : ℕ, ∃ X : Set (Site d → TileLabel P), X.Nonempty ∧ IsClosed X ∧
      (∀ g, Set.MapsTo (shift g) X X) ∧ StronglyIrreducible X ∧
      X ⊆ {x | IsTiling x} ∧
      ∀ m ≥ N, ∃ x ∈ X, ∀ g : Site d, torusQuotient d m g = 0 → shift g x = x := by
  let seed := adicConfiguration (d := d) 2 (by decide)
  let U := paintingStage seed
  obtain ⟨W, rule, N, hlegal⟩ := exists_latticeBlockCode_eventually_tiling h U
    (paintingStage_nonempty seed) (paintingStage_shift seed) adicPaintingStage_eventual_finite_separation
  let F := latticeBlockCode W rule
  let X := F '' U N
  have hcompact : IsCompact X := (paintingStage_isCompact seed N).image
    (continuous_latticeBlockCode W rule)
  have hSI : StronglyIrreducible X := (paintingStage_stronglyIrreducible seed N).image_of_hasBlockWindowOn
    (latticeBlockCode_hasBlockWindowOn W rule (U N))
  refine ⟨2 * N + 1, X, (paintingStage_nonempty seed N).image F, hcompact.isClosed,
    ?_, hSI, ?_, ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨shift g x, paintingStage_shift seed N g hx, latticeBlockCode_shift W rule g x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hlegal N le_rfl x hx
  · intro m hm
    obtain ⟨x, hx, hper⟩ := paintingStage_has_periodic d N m seed (by omega)
    refine ⟨F x, ⟨x, hx, rfl⟩, ?_⟩
    intro g hg
    have he := latticeBlockCode_shift W rule g x
    rw [hper g hg] at he
    exact he.symm

end ContinuousRectangleTilings
