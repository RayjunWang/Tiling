import Theorems.RectangleTilingsReflectedStationaryCollars
import Theorems.RectangleTilingsPhysicalCohortOutputs

/-! Join the actual outer cap core to its separate physical collars. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- A disjoint family of enclosure complements and the interior collar
shells together leave exactly the original physical columns. -/
theorem collar_cores_cover_puncture {ι : Type*} (I : Finset ι) (base : Finset (Site 3))
    (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer) :
    let core := base \ I.biUnion outer
    let shell (p : ι) := outer p \ inner p
    Disjoint core (I.biUnion shell) ∧
    (I : Set ι).PairwiseDisjoint shell ∧
    core ∪ I.biUnion shell = base \ I.biUnion inner := by
  intro core shell
  refine ⟨?_, fun p hp q hq hn => (hSep hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hv).1⟩)
  · ext u
    simp only [core, shell, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hb, hO⟩ | ⟨p, hp, hu, hi⟩)
      · exact ⟨hb, fun ⟨p, hp, h⟩ => hO ⟨p, hp, hInside p hp h⟩⟩
      · refine ⟨hBase p hp hu, ?_⟩
        rintro ⟨q, hq, hv⟩
        by_cases h : p = q
        · subst q; exact hi hv
        · exact Finset.disjoint_left.mp (hSep hp hq h) hu (hInside q hq hv)
    · rintro ⟨hb, hI⟩
      by_cases hO : ∃ p ∈ I, u ∈ outer p
      · obtain ⟨p, hp, hu⟩ := hO
        exact Or.inr ⟨p, hp, hu, fun h => hI ⟨p, hp, h⟩⟩
      · exact Or.inl ⟨hb, hO⟩

/-- A positive cap core and positive collar shells assemble at one
literal height. The union of their actual ports remains reserved. -/
theorem extruded_capCollars_assemble {ι : Type*} {P : Finset (Box 4)}
    (I : Finset ι) (base : Finset (Site 3)) (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer)
    (movie : Fin 4) (start : ℤ) (height : ℕ) (corePorts : Finset (Site 4)) (ports : ι → Finset (Site 4)) :
    let core := extrudedRegion movie start height (base \ I.biUnion outer)
    let shell (p : ι) := extrudedRegion movie start height (outer p \ inner p)
    let all := extrudedRegion movie start height (base \ I.biUnion inner)
    let allPorts := corePorts ∪ I.biUnion ports
    corePorts ⊆ core → FiniteRegionTiling P (core \ corePorts) →
    (∀ p ∈ I, ports p ⊆ shell p) → (∀ p ∈ I, FiniteRegionTiling P (shell p \ ports p)) →
    Disjoint corePorts (I.biUnion ports) ∧ (I : Set ι).PairwiseDisjoint ports ∧ allPorts ⊆ all ∧
      FiniteRegionTiling P (all \ allPorts) := by
  intro core shell all allPorts hCore hCTile hPorts hTile
  obtain ⟨hA, hB, hCover⟩ := collar_cores_cover_puncture I base outer inner hInside hBase hSep
  have hUnionShell : I.biUnion shell = extrudedRegion movie start height (I.biUnion fun p => outer p \ inner p) :=
    (extrudedRegion_biUnion movie start height I (fun p => outer p \ inner p)).symm
  have hDisj : Disjoint core (I.biUnion shell) := by
    rw [hUnionShell]
    exact extrudedRegion_disjoint _ _ _ hA
  have hEq : core ∪ I.biUnion shell = all := by
    rw [hUnionShell]
    change _ = extrudedRegion movie start height (base \ I.biUnion inner)
    rw [← hCover]
    ext u
    simp only [core, Finset.mem_union, mem_extrudedRegion]
    tauto
  obtain ⟨hPortSub, hPortDisj, hSTile, _⟩ := networkPrefix_disjointExportUnion I shell ports
    (fun _ hp _ hq hn => extrudedRegion_disjoint _ _ _ (hB hp hq hn)) hPorts hTile
  have hPortsCross := hDisj.mono hCore hPortSub
  have hPart : (core \ corePorts) ∪ ((I.biUnion shell) \ I.biUnion ports) = all \ allPorts := by
    rw [← hEq]
    ext u
    simp only [allPorts, Finset.mem_union, Finset.mem_sdiff]
    have hX : u ∈ core → u ∉ I.biUnion ports := fun hl hr => Finset.disjoint_left.mp hDisj hl (hPortSub hr)
    have hY : u ∈ I.biUnion shell → u ∉ corePorts := fun hr hl => Finset.disjoint_left.mp hDisj (hCore hl) hr
    tauto
  refine ⟨hPortsCross, hPortDisj, ?_, ?_⟩
  · rw [← hEq]
    exact Finset.union_subset (hCore.trans Finset.subset_union_left) (hPortSub.trans Finset.subset_union_right)
  · rw [← hPart]
    exact hCTile.union hSTile (hDisj.mono Finset.sdiff_subset Finset.sdiff_subset)

open ProjectedArray in
/-- Removing the neutral collar shells from a projected-neutral physical
slice leaves the cap core in the same projected charge class. -/
theorem cap_core_projected_zero_of_neutral_collars {Q : Finset (Box 3)} {ι : Type*}
    (hQ : TwoAxisCondition Q) (M : ℕ+) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (base : Finset (Site 3)) (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer)
    (hShells : ∀ p ∈ I, finiteRegionCharge (periodPalette M) (outer p \ inner p) = 0)
    (hZero : finiteRegionCharge Q (base \ I.biUnion inner) = 0) :
    finiteRegionCharge Q (base \ I.biUnion outer) = 0 := by
  obtain ⟨hDis, hPair, hCover⟩ := collar_cores_cover_puncture I base outer inner hInside hBase hSep
  have hShell : finiteRegionCharge Q (I.biUnion (fun p => outer p \ inner p)) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hPair]
    apply Finset.sum_eq_zero
    intro p hp
    exact finiteRegionCharge_projected_zero_of_period_zero hQ M hM _ (hShells p hp)
  rw [← hCover, finiteRegionCharge_union _ _ _ hDis, hShell, add_zero] at hZero
  exact hZero

end ContinuousRectangleTilings
