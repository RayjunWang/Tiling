import Theorems.RectangleTilingsOrdinaryStationaryFamily
import Theorems.RectangleTilingsCohortHoldingRooms

/-! Combine literal held rooms with positive enclosures of stationary rods. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem ProjectedArray.PhysicalCohortArrayPattern.holdingBoundary_chart_data
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {input : Finset (Site 3)}
    {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound) :
    A.holdingBoundary.carriers.card ≤ bound ∧
      (∀ p ∈ A.holdingBoundary.carriers, ∀ j,
        O.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.holdingBoundary.atom p) scale).lower j ∧
        (arrayFootprint movie (A.holdingBoundary.atom p) scale).upper j + (gap : ℤ) ≤ O.upper j) ∧
      ((A.holdingBoundary.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (A.holdingBoundary.atom p) scale).SeparatedBy
          (arrayFootprint movie (A.holdingBoundary.atom q) scale) (gap : ℤ)) := by
  refine ⟨Finset.card_image_le.trans (by simpa using A.count_le), ?_, ?_⟩
  · intro p hp j
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    rw [A.holdingBoundary_atom]
    exact A.clearance t j
  · intro p hp q hq hpq
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hq
    rw [A.holdingBoundary_atom, A.holdingBoundary_atom]
    exact A.separated t u (fun h => hpq (congrArg _ h))

namespace LiteralCohortTags

/-- Data passed to the ordinary event for a fixed stationary registry.
With grouped held arrays, the literal room stays one obstacle. -/
structure OrdinaryStationaryAtlas {σ : Type}
    (Q : Finset (Box 3)) (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat width : ℕ)
    (actual : σ → Finset (Site 3)) (long : σ → Fin 3) where
  box : σ → HalfOpenLatticeBox 3
  contains : ∀ p, actual p ⊆ (box p).finsetCells
  nested : ∀ p, (box p).IsNestedIn B
  positive : ∀ p j, (box p).lower j < (box p).upper j
  nonspanning : ∀ p, ProjectedRodExterior.NonspanningTwo B (box p)
  cuts : ∀ p j, IsCoarseAtlasCut B phase mesh fat j ((box p).lower j) ∧
    IsCoarseAtlasCut B phase mesh fat j ((box p).upper j)
  short : ∀ p j, j ≠ long p →
    (paletteHalo (box p) 1).upper j - (paletteHalo (box p) 1).lower j ≤ (width : ℤ)
  separated : Pairwise fun p q => (box p).SeparatedBy (box q) 1
  tiling : ∀ p, FiniteRegionTiling Q ((box p).finsetCells \ actual p)

namespace OrdinaryStationaryAtlas

variable {σ τ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
  {phase : Site 3} {mesh fat width : ℕ}
  {xs : σ → Finset (Site 3)} {ys : τ → Finset (Site 3)}
  {xLong : σ → Fin 3} {yLong : τ → Fin 3}

/-- Append two disjoint stationary families, including already positively
tileable held-room complements. The combined station mask is their union. -/
def append (X : OrdinaryStationaryAtlas Q B phase mesh fat width xs xLong)
    (Y : OrdinaryStationaryAtlas Q B phase mesh fat width ys yLong)
    (hCross : ∀ p q, (X.box p).SeparatedBy (Y.box q) 1) :
    OrdinaryStationaryAtlas Q B phase mesh fat width (Sum.elim xs ys) (Sum.elim xLong yLong) where
  box := Sum.elim X.box Y.box
  contains := fun | .inl p => X.contains p | .inr p => Y.contains p
  nested := fun | .inl p => X.nested p | .inr p => Y.nested p
  positive := fun | .inl p => X.positive p | .inr p => Y.positive p
  nonspanning := fun | .inl p => X.nonspanning p | .inr p => Y.nonspanning p
  cuts := fun | .inl p => X.cuts p | .inr p => Y.cuts p
  short := fun | .inl p => X.short p | .inr p => Y.short p
  separated := by
    rintro (p | p) (q | q) hn
    · exact X.separated (fun h => hn (congrArg Sum.inl h))
    · exact hCross p q
    · obtain ⟨j, hj⟩ := hCross q p
      exact ⟨j, hj.symm⟩
    · exact Y.separated (fun h => hn (congrArg Sum.inr h))
  tiling := fun | .inl p => X.tiling p | .inr p => Y.tiling p

theorem appendedMask [Fintype σ] [Fintype τ] :
    Finset.univ.biUnion (Sum.elim xs ys) =
      Finset.univ.biUnion xs ∪ Finset.univ.biUnion ys := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨p | p, hp⟩
    · exact Or.inl ⟨p, hp⟩
    · exact Or.inr ⟨p, hp⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨.inl p, hp⟩
    · exact ⟨.inr p, hp⟩

end OrdinaryStationaryAtlas
end LiteralCohortTags
end ContinuousRectangleTilings
