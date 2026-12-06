import Theorems.RectangleTilingsCapRunReadback
import Theorems.RectangleTilingsWrappedBottomAnnulusRestoration

/-! Raw cap charge and global restoration for actual outer run collars. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Replace the actual raw run footprints in a neutral cap slice by
the chosen outer collars. One original periodic side suffices for each
raw run, and the collar's two periodic transverse sides suffice even
when its long normal length has changed phase. Other native footprints
are retained literally in `fixed`. -/
theorem runCapPlan_projected_charge_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4)
    {ι : Type*} (I : Finset ι) (raw outer : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (base fixed : Finset (Site 3))
    (hRawSub : ∀ p ∈ I, (raw p).finsetCells ⊆ base \ fixed)
    (hOuterSub : ∀ p ∈ I, (outer p).finsetCells ⊆ base \ fixed)
    (hRawPair : (I : Set ι).PairwiseDisjoint fun p => (raw p).finsetCells)
    (hOuterPair : (I : Set ι).PairwiseDisjoint fun p => (outer p).finsetCells)
    (hRawOrder : ∀ p ∈ I, ∀ j, (raw p).lower j ≤ (raw p).upper j)
    (hOuterOrder : ∀ p ∈ I, ∀ j, (outer p).lower j ≤ (outer p).upper j)
    (hRawPeriod : ∀ p ∈ I, ∃ j, (M : ℤ) ∣ (raw p).upper j - (raw p).lower j)
    (hOuterPeriod : ∀ p ∈ I, ∀ j ≠ normal p, (M : ℤ) ∣ (outer p).upper j - (outer p).lower j)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie)
      (base \ (fixed ∪ I.biUnion (fun p => (raw p).finsetCells))) = 0) :
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ (fixed ∪ I.biUnion (fun p => (outer p).finsetCells))) = 0 := by
  have hProjected (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  have hRawZero (p : ι) (hp : p ∈ I) :
      finiteRegionCharge (deleteAxisPalette P movie) (raw p).finsetCells = 0 := by
    obtain ⟨j, hj⟩ := hRawPeriod p hp
    exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
      (raw p) (hRawOrder p hp) j hj
  have hOuterZero (p : ι) (hp : p ∈ I) :
      finiteRegionCharge (deleteAxisPalette P movie) (outer p).finsetCells = 0 := by
    let j := (normal p).succAbove (0 : Fin 2)
    exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
      (outer p) (hOuterOrder p hp) j (hOuterPeriod p hp j (Fin.succAbove_ne _ _))
  have hRawEqual := finiteRegionCharge_sdiff_neutral_reserves (base \ fixed) I
    (fun p => (raw p).finsetCells) hRawSub hRawPair hRawZero
  have hOuterEqual := finiteRegionCharge_sdiff_neutral_reserves (base \ fixed) I
    (fun p => (outer p).finsetCells) hOuterSub hOuterPair hOuterZero
  have hRawRegion : (base \ fixed) \ I.biUnion (fun p => (raw p).finsetCells) =
      base \ (fixed ∪ I.biUnion (fun p => (raw p).finsetCells)) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hOuterRegion : (base \ fixed) \ I.biUnion (fun p => (outer p).finsetCells) =
      base \ (fixed ∪ I.biUnion (fun p => (outer p).finsetCells)) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRawRegion] at hRawEqual
  rw [hOuterRegion] at hOuterEqual
  exact hOuterEqual.trans (hRawEqual.symm.trans hZero)

namespace ProjectedArray.PositiveArrayStage

/-- Consume exactly the globally tiled annulus union returned by the
separated collar compiler. No decomposition of that positive tiling
into individually chosen pieces is required. -/
theorem restore_foreign_annulus_union {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {ι : Type*} (I : Finset ι) (inner outer : ι → HalfOpenLatticeBox 3)
    (base fixed : Finset (Site 3)) (A B : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hNested : ∀ r ∈ I, (inner r).IsNestedIn (outer r))
    (hApart : (I : Set ι).PairwiseDisjoint fun r => (outer r).finsetCells)
    (hFixed : Disjoint fixed (I.biUnion fun r => (outer r).finsetCells))
    (hStage : PositiveArrayStage base A B
      (extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (outer r).finsetCells))) start height)
    (hAnnulus : FiniteRegionTiling P (extrudedRegion movie start height
      (I.biUnion fun r => (outer r).finsetCells \ (inner r).finsetCells))) :
    PositiveArrayStage base A B
      (extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (inner r).finsetCells))) start height := by
  let raw := fixed ∪ I.biUnion (fun r => (inner r).finsetCells)
  let annuli := I.biUnion fun r => (outer r).finsetCells \ (inner r).finsetCells
  have hCover : fixed ∪ I.biUnion (fun r => (outer r).finsetCells) = raw ∪ annuli := by
    ext u
    simp only [raw, annuli, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (hu | ⟨r, hr, hu⟩)
      · exact Or.inl (Or.inl hu)
      · by_cases hi : u ∈ (inner r).finsetCells
        · exact Or.inl (Or.inr ⟨r, hr, hi⟩)
        · exact Or.inr ⟨r, hr, hu, hi⟩
    · rintro ((hu | ⟨r, hr, hu⟩) | ⟨r, hr, hu, _⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨r, hr, (hNested r hr).finsetCells_subset hu⟩
      · exact Or.inr ⟨r, hr, hu⟩
  have hDisjoint : Disjoint raw annuli := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨r, hr, hCell⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨ho, hn⟩ := Finset.mem_sdiff.mp hCell
    rcases Finset.mem_union.mp hu with hu | hu
    · exact Finset.disjoint_left.mp hFixed hu (Finset.mem_biUnion.mpr ⟨r, hr, ho⟩)
    · obtain ⟨s, hs, hu⟩ := Finset.mem_biUnion.mp hu
      by_cases he : r = s
      · subst s
        exact hn hu
      · exact Finset.disjoint_left.mp (hApart hr hs he) ho ((hNested s hs).finsetCells_subset hu)
  have hReserve : extrudedRegion movie start height (fixed ∪ I.biUnion (fun r => (outer r).finsetCells)) =
      extrudedRegion movie start height raw ∪ extrudedRegion movie start height annuli := by
    rw [hCover]
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rw [hReserve] at hStage
  exact hStage.restoreReserve (extrudedRegion_disjoint movie start height hDisjoint) hAnnulus

end ProjectedArray.PositiveArrayStage

end ContinuousRectangleTilings
