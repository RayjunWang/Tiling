import Theorems.RectangleTilingsProjectedForeignFamily

/-! Restore the positive shells around the actual foreign omissions after
the common collector complement is tiled. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.FiniteRegionTiling

theorem restore_foreign_padding {P : Finset (Box 4)}
    {full retained raw padded : Finset (Site 4)} (hRaw : raw ⊆ padded)
    (hPadded : retained ∪ padded ⊆ full) (hAway : Disjoint padded retained)
    (hShell : FiniteRegionTiling P (padded \ raw))
    (hExterior : FiniteRegionTiling P (full \ (retained ∪ padded))) :
    FiniteRegionTiling P (full \ (retained ∪ raw)) := by
  have hSplit : (retained ∪ padded) \ (retained ∪ raw) = padded \ raw := by
    ext u
    constructor
    · intro hu
      obtain ⟨hU, hN⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨?_, fun h => hN (Finset.mem_union_right _ h)⟩
      rcases Finset.mem_union.mp hU with hr | hp
      · exact (hN (Finset.mem_union_left _ hr)).elim
      · exact hp
    · intro hu
      obtain ⟨hp, hN⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hr | hv
      · exact Finset.disjoint_left.mp hAway hp hr
      · exact hN hv
  exact tile_nested_shells (Finset.union_subset_union_right hRaw) hPadded
    (hSplit.symm ▸ hShell) hExterior

end ContinuousRectangleTilings.FiniteRegionTiling
