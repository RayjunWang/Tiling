import Theorems.RectangleTilingsPeriodicLaneEnclosure
import Theorems.RectangleTilingsForeignEnclosureGeometry

/-! Simultaneous bounded-reach all-period collars for the actual parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Normal spans may be arbitrarily long and have different axes.
Only short-side widths enter the uniform reach. Every positive shell
is derived from the raw one-period lane, with no all-period input
assumption. The result can feed the later separated run-cap collars. -/
theorem TwoAxisCondition.exists_positive_parkedLaneCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ cutoff : ℕ, ∀ {ι : Type*} (I : Finset ι) (ambient : HalfOpenLatticeBox 3)
      (lane : ι → PeriodicMovieClip M movie) (padding margin bound gap : ℕ),
      cutoff ≤ padding → 0 < bound →
      (∀ p ∈ I, (lane p).footprint.IsNestedIn ambient) →
      (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (lane p).footprint.upper j - (lane p).footprint.lower j) →
      (∀ p ∈ I, ∀ j ≠ (lane p).normal,
        (lane p).footprint.upper j - (lane p).footprint.lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j ≠ (lane p).normal, (bound : ℤ) < ambient.upper j - ambient.lower j) →
      (∀ p ∈ I, ∀ j ≠ (lane p).normal,
        ((lane p).footprint.lower j = ambient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
          (lane p).footprint.lower j - ambient.lower j) ∧
        ((lane p).footprint.upper j = ambient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
          ambient.upper j - (lane p).footprint.upper j)) →
      ((I : Set ι).Pairwise fun p q => (lane p).footprint.SeparatedBy (lane q).footprint
        (((gap + 2 * (bound + 2 * padding + (M : ℕ)) : ℕ) : ℤ))) →
      ∃ R : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (lane p).footprint.IsNestedIn (R p) ∧ (R p).IsNestedIn ambient) ∧
        (∀ p ∈ I, (R p).lower (lane p).normal = (lane p).footprint.lower (lane p).normal ∧
          (R p).upper (lane p).normal = (lane p).footprint.upper (lane p).normal) ∧
        (∀ p ∈ I, ∀ j, (M : ℤ) ∣ (R p).upper j - (R p).lower j) ∧
        (∀ p ∈ I, ∀ j ≠ (lane p).normal,
          (R p).upper j - (R p).lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p ∈ I, ∀ j,
          (lane p).footprint.lower j - (R p).lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ) ∧
            (R p).upper j - (lane p).footprint.upper j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p ∈ I, ∀ j ≠ (lane p).normal,
          ((R p).lower j = ambient.lower j ∨ (margin : ℤ) ≤ (R p).lower j - ambient.lower j) ∧
          ((R p).upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - (R p).upper j)) ∧
        ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) (gap : ℤ)) ∧
        (∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
          FiniteRegionTiling P (extrudedRegion movie start height
            (I.biUnion fun p => (R p).finsetCells \ (lane p).footprint.finsetCells))) := by
  obtain ⟨cutoff, shell⟩ := hP.exists_positive_periodicLaneAnnulus_four M hM movie
  refine ⟨cutoff, ?_⟩
  intro ι I ambient lane padding margin bound gap hCutoff hBoundPositive hNested hMin hBound hRoom hGap hPair
  have make (p : ↥I) := exists_periodicLaneEnclosure ambient (lane p).footprint (lane p).normal M
    padding margin bound hBoundPositive (hNested p p.property) (lane p).periodic
    (hBound p p.property) (hRoom p p.property) (hGap p p.property)
  choose enclosure hInner hOuter hLow hHigh hPer hWidth hBuffer hGrow hWall using make
  let R (p : ι) := if hp : p ∈ I then enclosure ⟨p, hp⟩ else (lane p).footprint
  have hR (p : ι) (hp : p ∈ I) : R p = enclosure ⟨p, hp⟩ := dif_pos hp
  let reach := bound + 2 * padding + (M : ℕ)
  have hGrowth (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (lane p).footprint.lower j - (R p).lower j ≤ (reach : ℤ) ∧
        (R p).upper j - (lane p).footprint.upper j ≤ (reach : ℤ) := by
    rw [hR p hp]
    exact hGrow ⟨p, hp⟩ j
  have hSeparate : (I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) (gap : ℤ) := by
    intro p hp q hq hn
    have hh := hPair hp hq hn
    have he : (((gap + 2 * (bound + 2 * padding + (M : ℕ)) : ℕ) : ℤ)) =
        (gap : ℤ) + (reach : ℤ) + (reach : ℤ) := by dsimp only [reach]; push_cast; ring
    rw [he] at hh
    exact hh.expanded_both (hGrowth p hp) (hGrowth q hq)
  refine ⟨R, ?_, ?_, ?_, ?_, hGrowth, ?_, hSeparate, ?_⟩
  · intro p hp
    rw [hR p hp]
    exact ⟨hInner _, hOuter _⟩
  · intro p hp
    rw [hR p hp]
    exact ⟨hLow _, hHigh _⟩
  · intro p hp
    rw [hR p hp]
    exact hPer _
  · intro p hp
    rw [hR p hp]
    exact hWidth ⟨p, hp⟩
  · intro p hp
    rw [hR p hp]
    exact hWall ⟨p, hp⟩
  · intro start height hHeight
    rw [extrudedRegion_biUnion]
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hn
      exact extrudedRegion_disjoint movie start height
        (((hSeparate hp hq hn).disjoint_finsetCells (Int.natCast_nonneg gap)).mono
          Finset.sdiff_subset Finset.sdiff_subset)
    · intro p hp
      rw [hR p hp]
      exact shell _ _ (lane p).normal (hInner _) (hMin p hp)
        (fun j => ((hBuffer ⟨p, hp⟩ j).1).imp id
          (fun hh => (Int.ofNat_le.mpr hCutoff).trans hh))
        (fun j => ((hBuffer ⟨p, hp⟩ j).2).imp id
          (fun hh => (Int.ofNat_le.mpr hCutoff).trans hh))
        (lane p).periodic (fun j _ => hPer _ j) start height hHeight

end ContinuousRectangleTilings
