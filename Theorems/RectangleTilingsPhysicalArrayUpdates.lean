import Theorems.RectangleTilingsBoundedPhysicalHoleFiller
import Theorems.RectangleTilingsLiteralArrayStages
import Theorems.RectangleTilingsLongHoleExport

/-! Original upward array updates in an actual physical stationary slab. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open BoundedHoleSchedule

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

def ArrayBoundary.upwardBy (A : ArrayBoundary P movie scale) (inc : ArrayCarrier P → ℕ) :
    ArrayBoundary P movie scale := { A with height := fun p => A.height p + inc p }

theorem upwardWithPhysicalBackground_positive (A : ArrayBoundary P movie scale) (inc : ArrayCarrier P → ℕ)
    (M height : ℕ) (start : ℤ) (base blocked : Finset (Site 3)) (hBlocked : blocked ⊆ base)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ height)
    (hFit : ∀ p ∈ A.carriers, A.height p + inc p ≤ height)
    (hInc : ∀ p ∈ A.carriers, (p.1.val movie : ℕ) ∣ inc p)
    (hRoom : ∀ p ∈ A.carriers, (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base \ blocked)
    (hFill : FiniteRegionTiling (deleteAxisPalette P movie)
      ((base \ blocked) \ A.carriers.biUnion (fun p => (arrayFootprint movie (A.atom p) scale).finsetCells))) :
    PositiveArrayStage base A (A.upwardBy inc) (extrudedRegion movie start height blocked) start height := by
  let B := A.upwardBy inc
  have hA : A.Fits (base \ blocked) height := fun p hp => ⟨by have h := hFit p hp; omega, hRoom p hp⟩
  have hB : B.Fits (base \ blocked) height := fun p hp => ⟨hFit p hp, hRoom p hp⟩
  have hIn : A.below start ⊆ extrudedRegion movie start height (base \ blocked) := ArrayBoundary.below_subset hA start
  have hOut : B.above start height ⊆ extrudedRegion movie start height (base \ blocked) := ArrayBoundary.above_subset hB start
  have hDis : Disjoint (extrudedRegion movie start height blocked) (extrudedRegion movie start height (base \ blocked)) :=
    extrudedRegion_disjoint movie start height Finset.sdiff_disjoint.symm
  have hBase (p : ArrayCarrier P) (hp : p ∈ A.carriers) :
      (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base := (hRoom p hp).trans Finset.sdiff_subset
  have hTile := arrayHeightStage_positive A.carriers movie M scale height start (base \ blocked) A.atom inc
    hM hH hFit hInc hRoom A.disjoint hFill
  change FiniteRegionTiling P (extrudedRegion movie start height (base \ blocked) \
    (A.below start ∪ B.above start height)) at hTile
  refine ⟨(fun p hp => ⟨(hA p hp).1, hBase p hp⟩), (fun p hp => ⟨hFit p hp, hBase p hp⟩), ?_, ?_,
    hDis.mono_right (Finset.union_subset hIn hOut), ?_⟩
  · intro u hu
    obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hBlocked hb⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hUp, hu⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    obtain ⟨hLow, _, hv⟩ := (mem_extrudedRegion _ _ _ _ _).mp hv
    by_cases h : p = q
    · subst q
      change u movie < start + (A.height p : ℤ) at hUp
      change start + ((A.height p + inc p : ℕ) : ℤ) ≤ u movie at hLow
      omega
    · exact Finset.disjoint_left.mp (A.disjoint hp hq h) hu hv
  · rw [extrudedRegion_sdiff_set, sdiff_sdiff_left] at hTile
    exact hTile

/-- The periodic upward stage derives its projected background from the
literal physical holes and array footprints, with no supplied tiling. -/
theorem exists_uniform_upwardWithPhysicalColumns (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ ∀ countBound bound : ℕ,
      ∃ margin gap room : ℕ, ∀ {ι : Type} (scale : ℕ) (base : HalfOpenLatticeBox 2)
        (baseStart : ℤ) (baseHeight : ℕ) (physical : Finset ι) (F : ι → HalfOpenLatticeBox 3)
        (A : ArrayBoundary P movie scale) (inc : ArrayCarrier P → ℕ) (start : ℤ) (height : ℕ),
      room ≤ baseHeight → (∀ j, (room : ℤ) ≤ base.upper j - base.lower j) →
      physical.card + A.carriers.card ≤ countBound →
      Geometry minimum bound margin (gap : ℤ) baseStart baseHeight base (physical.disjSum A.carriers)
        (Sum.elim F (fun p => arrayFootprint movie (A.atom p) scale)) →
      let cells := tailPrismCells baseStart baseHeight base.finsetCells
      let blocked := physical.biUnion (fun p => (F p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P movie) (cells \ blocked) = 0 →
      (M : ℕ) ∣ height → (∀ p ∈ A.carriers, A.height p + inc p ≤ height) →
      (∀ p ∈ A.carriers, (p.1.val movie : ℕ) ∣ inc p) →
      PositiveArrayStage cells A (A.upwardBy inc) (extrudedRegion movie start height blocked) start height := by
  classical
  let Q := deleteAxisPalette P movie
  have hQ := hP.deleteAxisPalette movie
  obtain ⟨D, hD, fill⟩ := hQ.exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hMQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (movie.succAbove j)
  obtain ⟨minimum, hMin, fill⟩ := fill M hMQ hDM
  refine ⟨minimum, hMin, fun countBound bound => ?_⟩
  obtain ⟨margin, gap, room, fill⟩ := fill countBound bound
  refine ⟨margin, gap, room, ?_⟩
  intro ι scale base baseStart baseHeight physical F A inc start height hH hW hCount hGeom cells blocked
    hCharge hDiv hFit hInc
  let old := physical.disjSum A.carriers
  let B (p : ArrayCarrier P) := arrayFootprint movie (A.atom p) scale
  let boxes : ι ⊕ ArrayCarrier P → HalfOpenLatticeBox 3 := Sum.elim F B
  let active := A.carriers.biUnion (fun p => (B p).finsetCells)
  have hB (p : ι ⊕ ArrayCarrier P) (hp : p ∈ old) : (boxes p).finsetCells ⊆ cells := by
    change _ ⊆ tailPrismCells baseStart baseHeight base.finsetCells
    rw [tailPrismCells_box]
    exact (hGeom.nested p hp).finsetCells_subset
  have hBlocked : blocked ⊆ cells := Finset.biUnion_subset.mpr fun p hp =>
    hB (Sum.inl p) (Finset.inl_mem_disjSum.mpr hp)
  have hRoom (p : ArrayCarrier P) (hp : p ∈ A.carriers) : (B p).finsetCells ⊆ cells \ blocked := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hB (Sum.inr p) (Finset.inr_mem_disjSum.mpr hp) hu, ?_⟩
    intro hv
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have hd := hGeom.cells_pairwiseDisjoint (Int.natCast_nonneg _)
      (Finset.inr_mem_disjSum.mpr hp) (Finset.inl_mem_disjSum.mpr hq) (Sum.inr_ne_inl)
    exact Finset.disjoint_left.mp hd hu hv
  have hACells : old.biUnion (fun p => (boxes p).finsetCells) = blocked ∪ active := by
    ext u
    simp only [old, boxes, blocked, active, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, hu⟩
      cases p with
      | inl p => exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      | inr p => exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
      · exact ⟨Sum.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩
  have hACharge : finiteRegionCharge Q active = 0 :=
    (FiniteRegionTiling.biUnion A.carriers (fun p => (B p).finsetCells) A.disjoint
      (fun p _ => arrayFootprint_positive movie (A.atom p) scale)).charge_eq_zero
  have hSplit : (cells \ blocked) \ active = cells \ (blocked ∪ active) :=
    sdiff_sdiff cells blocked active
  have hz : finiteRegionCharge Q (cells \ old.biUnion (fun p => (boxes p).finsetCells)) = 0 := by
    rw [hACells, ← hSplit,
      finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hRoom),
      hACharge, sub_zero]
    exact hCharge
  have hTiling := fill base old boxes baseStart baseHeight hW hH (by simpa [old] using hCount) hGeom hz
  have hTiling' : FiniteRegionTiling Q ((cells \ blocked) \ active) := by
    rw [hSplit, ← hACells]
    exact hTiling
  exact upwardWithPhysicalBackground_positive A inc M height start cells blocked hBlocked
    (fun R hR => hM R hR movie) hDiv hFit hInc hRoom hTiling'

end ContinuousRectangleTilings.ProjectedArray
