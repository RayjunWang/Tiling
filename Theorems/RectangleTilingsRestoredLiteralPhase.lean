import Theorems.RectangleTilingsActualLiteralWrappedPhase
import Theorems.RectangleTilingsRestoreForeignPadding

/-! Remove the temporary enlargements from an actual filled phase.
The remaining omissions are exactly the original stationary cells and
the actual terminal clips. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.FiniteRegionTiling

theorem restore_literalPhase_padding_four {P : Finset (Box 4)}
    (movie : Fin 4) (start : ℤ) (height : ℕ)
    (base physical raw padded : Finset (Site 3)) (terminal : Finset (Site 4))
    (hRaw : raw ⊆ padded) (hPhysical : physical ⊆ base) (hPadded : padded ⊆ base)
    (hFit : terminal ⊆ extrudedRegion movie start height (base \ (physical ∪ padded)))
    (hSeparate : Disjoint padded physical)
    (hShell : FiniteRegionTiling P (extrudedRegion movie start height (padded \ raw)))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height base \
      ((terminal ∪ extrudedRegion movie start height padded) ∪ extrudedRegion movie start height physical))) :
    FiniteRegionTiling P
      (extrudedRegion movie start height (base \ (physical ∪ raw)) \ terminal) := by
  let full := extrudedRegion movie start height base
  let native := extrudedRegion movie start height physical
  let inner := extrudedRegion movie start height raw
  let outer := extrudedRegion movie start height padded
  have hSubset {A B : Finset (Site 3)} (h : A ⊆ B) :
      extrudedRegion movie start height A ⊆ extrudedRegion movie start height B := by
    intro u hu
    obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, h hb⟩
  have hIn : terminal ⊆ full := hFit.trans (hSubset Finset.sdiff_subset)
  have hT : Disjoint outer terminal := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu ht
    have hA := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hB := (mem_extrudedRegion _ _ _ _ _).mp (hFit ht)
    exact (Finset.mem_sdiff.mp hB.2.2).2 (Finset.mem_union_right _ hA.2.2)
  have hN : Disjoint outer native := extrudedRegion_disjoint _ _ _ hSeparate
  have hRoom : (terminal ∪ native) ∪ outer ⊆ full :=
    Finset.union_subset (Finset.union_subset hIn (hSubset hPhysical)) (hSubset hPadded)
  have hSep : Disjoint outer (terminal ∪ native) := Finset.disjoint_union_right.mpr ⟨hT, hN⟩
  have hPad : FiniteRegionTiling P (outer \ inner) := by
    change FiniteRegionTiling P (extrudedRegion movie start height padded \ extrudedRegion movie start height raw)
    rwa [← extrudedRegion_sdiff_set]
  have hExt : FiniteRegionTiling P (full \ ((terminal ∪ native) ∪ outer)) := by
    change FiniteRegionTiling P (full \ ((terminal ∪ outer) ∪ native)) at hFill
    simpa only [Finset.union_right_comm] using hFill
  have hRestored := restore_foreign_padding (hSubset hRaw) hRoom hSep hPad hExt
  have hRegion : full \ ((terminal ∪ native) ∪ inner) =
      extrudedRegion movie start height (base \ (physical ∪ raw)) \ terminal := by
    rw [extrudedRegion_sdiff_set]
    have hUnion : extrudedRegion movie start height (physical ∪ raw) = native ∪ inner := by
      ext u
      simp only [native, inner, mem_extrudedRegion, Finset.mem_union]
      tauto
    rw [hUnion]
    change full \ ((terminal ∪ native) ∪ inner) = (full \ (native ∪ inner)) \ terminal
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  exact hRegion ▸ hRestored

end ContinuousRectangleTilings.FiniteRegionTiling