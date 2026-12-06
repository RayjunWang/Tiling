import Theorems.RectangleTilingsShoulderedSelectedPreparedWallEvent

/-! Read late array clearance on the actual emitted array inventory. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

theorem scheduledPort_clears_mergedArrayInventory
    {P : Finset (Box 4)} {movie : Fin 4} {scale requested mesh arrayGap : ℕ}
    {τ : Type} [Fintype τ] (X : HalfOpenLatticeBox 3)
    (inventory : ArrayBoundary P movie scale) (localArrays : τ → ArrayBoundary P movie scale)
    (hCarriers : inventory.carriers = Finset.univ.biUnion (fun z => (localArrays z).carriers))
    (hAtoms : ∀ z p, p ∈ (localArrays z).carriers → inventory.atom p = (localArrays z).atom p)
    (hLarge : requested ≤ mesh + arrayGap)
    (hClear : ∃ owner : Option τ, ∀ z, ∀ p ∈ (localArrays z).carriers,
      X.SeparatedBy (arrayFootprint movie ((localArrays z).atom p) scale)
        (ordinaryArrayPortGap owner z requested mesh arrayGap)) :
    ∀ p ∈ inventory.carriers, X.SeparatedBy (arrayFootprint movie (inventory.atom p) scale) (requested : ℤ) := by
  intro p hp
  rw [hCarriers] at hp
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨owner, hOwner⟩ := hClear
  rw [hAtoms z p hz]
  exact (hOwner z p hz).lower_gap (le_ordinaryArrayPortGap owner z hLarge)

end ContinuousRectangleTilings.LiteralCohortTags
