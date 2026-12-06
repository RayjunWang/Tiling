import Theorems.RectangleTilingsPhaseCapWrapperCharge
import Theorems.RectangleTilingsPeriodicCellPhaseProcessor
import Theorems.RectangleTilingsAlignedStraightFamily

/-! Restore the full physical wrapper and the padding of waiting streams. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- A checked positive padding can be filled after recoding, while the
literal inner footprint and all other reserved regions stay in place. -/
theorem FiniteRegionTiling.restore_relative_region {d : ℕ} {P : Finset (Box d)}
    {whole keep outer inner : Finset (Site d)}
    (hOuter : outer ⊆ whole) (hIn : inner ⊆ outer) (hKeep : Disjoint keep outer)
    (hFill : FiniteRegionTiling P (whole \ (keep ∪ outer))) (hPatch : FiniteRegionTiling P (outer \ inner)) :
    FiniteRegionTiling P (whole \ (keep ∪ inner)) := by
  have hSep : Disjoint (whole \ (keep ∪ outer)) (outer \ inner) :=
    (Finset.sdiff_disjoint.mono_right Finset.subset_union_right).mono_right Finset.sdiff_subset
  have hEq : (whole \ (keep ∪ outer)) ∪ (outer \ inner) = whole \ (keep ∪ inner) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hw, hn⟩ | ⟨ho, hn⟩)
      · exact ⟨hw, fun h => hn (h.imp id (hIn ·))⟩
      · refine ⟨hOuter ho, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.mp hKeep h ho
        · exact hn h
    · rintro ⟨hw, hn⟩
      by_cases h : u ∈ outer
      · exact Or.inr ⟨h, fun h' => hn (Or.inr h')⟩
      · exact Or.inl ⟨hw, fun h' => h'.elim (fun hh => hn (Or.inl hh)) h⟩
  exact hEq ▸ hFill.union hPatch hSep

/-- Put the entire cap-and-room wrapper back into the stage around the
original physical holes. A foreign carrier crossing a cap is kept as
one literal rectangle through the full movie interval. -/
theorem finish_with_projected_phaseWrapper_four {P : Finset (Box 4)} (movie : Fin 4)
    (start : ℤ) (height : ℕ) (base wrapper physical foreign : Finset (Site 3)) (target : Finset (Site 4))
    (hH : ∀ R ∈ P, (R movie : ℕ) ∣ height) (hW : wrapper ⊆ base) (hPhys : physical ⊆ wrapper)
    (hNoTarget : Disjoint target (extrudedRegion movie start height wrapper))
    (hWrapper : FiniteRegionTiling (deleteAxisPalette P movie) ((wrapper \ physical) \ foreign))
    (hCentral : FiniteRegionTiling P
      (extrudedRegion movie start height base \
        ((target ∪ extrudedRegion movie start height foreign) ∪ extrudedRegion movie start height wrapper))) :
    FiniteRegionTiling P
      (extrudedRegion movie start height base \
        ((target ∪ extrudedRegion movie start height foreign) ∪ extrudedRegion movie start height physical)) := by
  let total := extrudedRegion movie start height base
  let W := extrudedRegion movie start height wrapper
  let F := extrudedRegion movie start height foreign
  let H := extrudedRegion movie start height physical
  have hW' : W ⊆ total := by
    intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hW hp⟩
  have hInner := hWrapper.extruded movie start height hH
  rw [extrudedRegion_sdiff_set, extrudedRegion_sdiff_set] at hInner
  let added := (W \ H) \ F
  change FiniteRegionTiling P added at hInner
  have hDis : Disjoint (total \ ((target ∪ F) ∪ W)) added :=
    (Finset.sdiff_disjoint.mono_right Finset.subset_union_right).mono_right
      (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hPart : (total \ ((target ∪ F) ∪ W)) ∪ added = total \ ((target ∪ F) ∪ H) := by
    ext u
    have hPH (hu : u ∈ H) : u ∈ W := by
      obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhys hp⟩
    have hNH (hu : u ∈ W) : u ∉ target := fun ht => Finset.disjoint_left.mp hNoTarget ht hu
    simp only [added, Finset.mem_union, Finset.mem_sdiff]
    tauto
  exact hPart ▸ hCentral.union hInner hDis

end ContinuousRectangleTilings

