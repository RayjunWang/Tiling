import Theorems.RectangleTilingsPrescribedArrayBirthStage
import Theorems.RectangleTilingsPhysicalArrayUpdates

/-! Simultaneous movie stages in disjoint projected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base₁ base₂ : Finset (Site 3)} {height : ℕ}

private theorem positiveFootprint (p : ArrayCarrier P) (hScale : 0 < scale) :
    p.2 ∈ (arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).finsetCells := by
  apply ((arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).mem_finsetCells_iff _).mpr
  intro j
  change p.2 j ≤ p.2 j ∧ p.2 j < p.2 j + ((scale * (deleteAxisBox movie p.1.val j : ℕ) : ℕ) : ℤ)
  exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie p.1.val j).pos)⟩

theorem disjointCarriers {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height)
    (hApart : Disjoint base₁ base₂) (hScale : 0 < scale) : Disjoint A.carriers B.carriers := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hm := positiveFootprint (movie := movie) p hScale
  exact Finset.disjoint_left.mp hApart ((hA p hp).2 hm) ((hB p hq).2 hm)

/-- Retain exact keys and heights when the array lanes lie in disjoint
projected rooms. -/
def spatialUnion (A B : ArrayBoundary P movie scale)
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height)
    (hApart : Disjoint base₁ base₂) : ArrayBoundary P movie scale where
  carriers := A.carriers ∪ B.carriers
  height p := if p ∈ A.carriers then A.height p else B.height p
  disjoint := by
    intro p hp q hq hne
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact A.disjoint hp hq hne
    · exact hApart.mono (hA p hp).2 (hB q hq).2
    · exact hApart.symm.mono (hB p hp).2 (hA q hq).2
    · exact B.disjoint hp hq hne

private theorem spatialUnion_atom_left {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    {p : ArrayCarrier P} (hp : p ∈ A.carriers) : (A.spatialUnion B hA hB hApart).atom p = A.atom p := by
  simp only [atom, spatialUnion, if_pos hp]

private theorem spatialUnion_atom_right {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) {p : ArrayCarrier P} (hp : p ∈ B.carriers) :
    (A.spatialUnion B hA hB hApart).atom p = B.atom p := by
  have hn : p ∉ A.carriers := fun ha => Finset.disjoint_left.mp (disjointCarriers hA hB hApart hScale) ha hp
  simp only [atom, spatialUnion, if_neg hn]

theorem spatialUnion_fits {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) : (A.spatialUnion B hA hB hApart).Fits (base₁ ∪ base₂) height := by
  intro p hp
  change p ∈ A.carriers ∪ B.carriers at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · have h := hA p hp
    change ((A.spatialUnion B hA hB hApart).atom p).height ≤ height ∧ _
    rw [spatialUnion_atom_left hA hB hApart hp]
    exact ⟨h.1, h.2.trans Finset.subset_union_left⟩
  · have h := hB p hp
    change ((A.spatialUnion B hA hB hApart).atom p).height ≤ height ∧ _
    rw [spatialUnion_atom_right hA hB hApart hScale hp]
    exact ⟨h.1, h.2.trans Finset.subset_union_right⟩

private theorem spatialUnion_regions {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (F : Atom P → Finset (Site 4)) :
    (A.spatialUnion B hA hB hApart).carriers.biUnion (fun p => F ((A.spatialUnion B hA hB hApart).atom p)) =
      A.carriers.biUnion (fun p => F (A.atom p)) ∪ B.carriers.biUnion (fun p => F (B.atom p)) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp, hu⟩
    change p ∈ A.carriers ∪ B.carriers at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Or.inl ⟨p, hp, (spatialUnion_atom_left hA hB hApart hp) ▸ hu⟩
    · exact Or.inr ⟨p, hp, (spatialUnion_atom_right hA hB hApart hScale hp) ▸ hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, Finset.mem_union_left _ hp, (spatialUnion_atom_left hA hB hApart hp).symm ▸ hu⟩
    · exact ⟨p, Finset.mem_union_right _ hp, (spatialUnion_atom_right hA hB hApart hScale hp).symm ▸ hu⟩

theorem spatialUnion_below {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (start : ℤ) :
    (A.spatialUnion B hA hB hApart).below start = A.below start ∪ B.below start :=
  spatialUnion_regions hA hB hApart hScale (fun a =>
    extrudedRegion movie start a.height (arrayFootprint movie a scale).finsetCells)

theorem spatialUnion_above {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (start : ℤ) :
    (A.spatialUnion B hA hB hApart).above start height = A.above start height ∪ B.above start height :=
  spatialUnion_regions hA hB hApart hScale (fun a =>
    extrudedRegion movie (start + (a.height : ℤ)) (height - a.height) (arrayFootprint movie a scale).finsetCells)

end ArrayBoundary

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base₁ base₂ : Finset (Site 3)} {start : ℤ} {height : ℕ}
variable {a b c d : ArrayBoundary P movie scale} {R S : Finset (Site 4)}

/-- An active array room may run at the same time as unrelated waiting
arrays. Each side of the projected partition retains its own outlets. -/
theorem spatialUnion (L : PositiveArrayStage base₁ a b R start height)
    (U : PositiveArrayStage base₂ c d S start height)
    (hApart : Disjoint base₁ base₂) (hScale : 0 < scale) :
    PositiveArrayStage (base₁ ∪ base₂)
      (a.spatialUnion c L.inputFits U.inputFits hApart)
      (b.spatialUnion d L.outputFits U.outputFits hApart) (R ∪ S) start height := by
  let X := extrudedRegion movie start height base₁
  let Y := extrudedRegion movie start height base₂
  have hBase : extrudedRegion movie start height (base₁ ∪ base₂) = X ∪ Y := by
    ext u
    simp only [X, Y, mem_extrudedRegion, Finset.mem_union]
    tauto
  have hXY : Disjoint X Y := extrudedRegion_disjoint movie start height hApart
  have hA := ArrayBoundary.below_subset L.inputFits start
  have hB := ArrayBoundary.above_subset L.outputFits start
  have hC := ArrayBoundary.below_subset U.inputFits start
  have hD := ArrayBoundary.above_subset U.outputFits start
  have hLeft : R ∪ (a.below start ∪ b.above start height) ⊆ X :=
    Finset.union_subset L.reserveSubset (Finset.union_subset hA hB)
  have hRight : S ∪ (c.below start ∪ d.above start height) ⊆ Y :=
    Finset.union_subset U.reserveSubset (Finset.union_subset hC hD)
  refine ⟨ArrayBoundary.spatialUnion_fits L.inputFits U.inputFits hApart hScale,
    ArrayBoundary.spatialUnion_fits L.outputFits U.outputFits hApart hScale, ?_, ?_, ?_, ?_⟩
  · rw [hBase]
    exact Finset.union_subset (L.reserveSubset.trans Finset.subset_union_left)
      (U.reserveSubset.trans Finset.subset_union_right)
  · rw [ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨L.boundaryDisjoint, hXY.mono hA hD⟩,
      Finset.disjoint_union_right.mpr ⟨hXY.symm.mono hC hB, U.boundaryDisjoint⟩⟩
  · rw [ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    rw [show (a.below start ∪ c.below start) ∪ (b.above start height ∪ d.above start height) =
      (a.below start ∪ b.above start height) ∪ (c.below start ∪ d.above start height) by ac_rfl]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨L.reserveDisjoint,
      hXY.mono L.reserveSubset (Finset.union_subset hC hD)⟩, Finset.disjoint_union_right.mpr
      ⟨hXY.symm.mono U.reserveSubset (Finset.union_subset hA hB), U.reserveDisjoint⟩⟩
  · rw [hBase, ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    let XL := R ∪ (a.below start ∪ b.above start height)
    let YR := S ∪ (c.below start ∪ d.above start height)
    have hPart : (X ∪ Y) \ (XL ∪ YR) = (X \ XL) ∪ (Y \ YR) := by
      ext u
      have hX : u ∈ XL → u ∈ X := fun h => hLeft h
      have hY : u ∈ YR → u ∈ Y := fun h => hRight h
      have hDis : u ∈ X → u ∉ Y := fun h => Finset.disjoint_left.mp hXY h
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hR : (R ∪ S) ∪ ((a.below start ∪ c.below start) ∪ (b.above start height ∪ d.above start height)) =
        XL ∪ YR := by
      dsimp only [XL, YR]
      ac_rfl
    rw [hR, hPart]
    exact L.positive.union U.positive (hXY.mono Finset.sdiff_subset Finset.sdiff_subset)

end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray

