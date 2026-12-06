import Theorems.RectangleTilingsWallProtectedPrimitiveExportsWidthFirst
import Theorems.RectangleTilingsAuxiliaryBaseCompiler
import Theorems.RectangleTilingsRefineStageReserves

/-! The auxiliary cover keeps the same native port widths after the early guard is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_wallProtectedAuxiliaryBand_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ transverse : ℕ, 0 < transverse ∧
    let time := 2 * C + (M : ℕ)
    ∀ (bound : ℕ) (A : HalfOpenLatticeBox 3) (U : Finset (Site 3))
      (cover : AuxiliaryBasePrimitiveCover M transverse bound U) (movie : Fin 4) (start : ℤ) (height : ℕ),
    U ⊆ A.finsetCells → time ≤ height →
    ∃ box : Fin cover.count → HalfOpenLatticeBox 4,
      let ports := Finset.univ.biUnion fun p => (box p).finsetCells
      let full := extrudedRegion movie start height U
      (∀ p, let support := movie.succAbove (cover.normal p)
        (box p).lower support = (cover.box p).lower (cover.normal p) ∧
        (box p).upper support = (cover.box p).upper (cover.normal p) ∧
        (box p).upper movie = start + (height : ℤ) ∧
        ∀ j ≠ support, (C : ℤ) ≤ (box p).upper j - (box p).lower j ∧
          (box p).upper j - (box p).lower j < (C : ℤ) + (M : ℤ)) ∧
      (∀ p j, j ≠ cover.normal p →
        guard ≤ (box p).lower (movie.succAbove j) - A.lower j ∧
        guard ≤ A.upper j - (box p).upper (movie.succAbove j)) ∧
      (Pairwise fun p q => (projectedLatticeBox (box p) movie).SeparatedBy (projectedLatticeBox (box q) movie) guard) ∧
      (Pairwise fun p q => Disjoint (box p).finsetCells (box q).finsetCells) ∧
      ports ⊆ full ∧ FiniteRegionTiling P (full \ ports) ∧ finiteRegionCharge P ports = finiteRegionCharge P full := by
  classical
  obtain ⟨C, hC, hFloor, select⟩ := hP.exists_wallProtectedPrimitiveExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨L, hL, select⟩ := select guard hGuard
  let transverse := L.toNat
  have hWidth : (transverse : ℤ) = L := Int.toNat_of_nonneg hL.le
  refine ⟨transverse, Int.natCast_pos.mp (hWidth.symm ▸ hL), ?_⟩
  intro time bound A U cover movie start height hAmbient hHeight
  let I : Finset (Fin cover.count) := Finset.univ
  let region (p : Fin cover.count) := extrudedRegion movie start height (cover.box p).finsetCells
  have hPositive (p : Fin cover.count) (j : Fin 3) : (cover.box p).lower j < (cover.box p).upper j := by
    by_cases hj : j = cover.normal p
    · subst j
      exact (cover.geometry p).supportPositive
    · apply sub_pos.mp
      rw [← hWidth] at hL
      exact hL.trans_le ((cover.geometry p).transverseFat j hj)
  have hSub (p : Fin cover.count) : (cover.box p).finsetCells ⊆ U := by
    intro x hx
    have h : x ∈ Finset.univ.biUnion (fun q => (cover.box q).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩
    rwa [cover.cover] at h
  have hNest (p : Fin cover.count) : (cover.box p).IsNestedIn A := by
    intro j
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPositive p) ((hSub p).trans hAmbient) j
    exact ⟨hl, (hPositive p j).le, hu⟩
  have hPair : (I : Set (Fin cover.count)).PairwiseDisjoint fun p => (cover.box p).cells := by
    intro p _ q _ hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (cover.disjoint hn)
      (((cover.box p).mem_finsetCells_iff x).mpr hx) (((cover.box q).mem_finsetCells_iff x).mpr hy)
  obtain ⟨box, hAt, hMargins, hSeparation⟩ := select I A cover.box cover.normal movie (fun _ => start) (fun _ => height)
    hPair (fun p _ => hNest p)
    (fun p _ j hj => hWidth ▸ (cover.geometry p).transverseFat j hj)
    (fun p _ => (cover.geometry p).supportPositive) (fun p _ => (cover.geometry p).supportPeriod) (fun _ _ => hHeight)
  let ports := I.biUnion fun p => (box p).finsetCells
  let full := extrudedRegion movie start height U
  have hRegions : I.biUnion region = full := by
    change I.biUnion (fun p => extrudedRegion movie start height (cover.box p).finsetCells) =
      extrudedRegion movie start height U
    rw [← extrudedRegion_biUnion, cover.cover]
  have hLocalSub (p : Fin cover.count) : (box p).finsetCells ⊆ region p := (hAt p (Finset.mem_univ p)).2.2.2.2.1
  have hLocalPositive (p : Fin cover.count) : FiniteRegionTiling P (region p \ (box p).finsetCells) :=
    (hAt p (Finset.mem_univ p)).2.2.2.2.2.1
  have hRegionPair : Pairwise fun p q => Disjoint (region p) (region q) :=
    fun _ _ h => extrudedRegion_disjoint movie start height (cover.disjoint h)
  have hPortPair : Pairwise fun p q => Disjoint (box p).finsetCells (box q).finsetCells :=
    fun p q h => (hRegionPair h).mono (hLocalSub p) (hLocalSub q)
  have hPortSub : ports ⊆ full := hRegions ▸ Finset.biUnion_mono (fun p _ => hLocalSub p)
  have hTile : FiniteRegionTiling P (full \ ports) := by
    rw [← hRegions]
    exact FiniteRegionTiling.biUnion_relative I region (fun p => (box p).finsetCells)
      (fun _ _ _ _ h => hRegionPair h) (fun p _ => hLocalSub p) (fun p _ => hLocalPositive p)
  have hCharge := finiteRegionCharge_sdiff_of_subset P full ports hPortSub
  rw [hTile.charge_eq_zero] at hCharge
  refine ⟨box, ?_, fun p => hMargins p (Finset.mem_univ p),
    (fun {_ _} h => hSeparation (Finset.mem_univ _) (Finset.mem_univ _) h), hPortPair, hPortSub, hTile,
    (sub_eq_zero.mp hCharge.symm).symm⟩
  intro p
  obtain ⟨hl, hu, hf, hw, _, _, _⟩ := hAt p (Finset.mem_univ p)
  exact ⟨hl, hu, hf, hw⟩

end ContinuousRectangleTilings
