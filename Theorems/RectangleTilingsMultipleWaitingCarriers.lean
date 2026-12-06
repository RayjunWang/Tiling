import Theorems.RectangleTilingsDenseIdle

/-! Fill the empty cells inside all waiting dense carriers simultaneously. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

/-- A finite disjoint family of waiting carriers can be opened
simultaneously. Every occupied cell and other reserve stays excluded. -/
theorem finiteRegionTiling_fill_waiting_carriers {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (whole reserves : Finset (Site d)) (I : Finset ι) (carrier kept : ι → Finset (Site d))
    (hin : ∀ i ∈ I, carrier i ⊆ whole) (hkeep : ∀ i ∈ I, kept i ⊆ carrier i)
    (hdis : (I : Set ι).PairwiseDisjoint carrier)
    (hclear : ∀ i ∈ I, Disjoint (carrier i) reserves)
    (houtside : FiniteRegionTiling P (whole \ (reserves ∪ I.biUnion carrier)))
    (hinside : ∀ i ∈ I, FiniteRegionTiling P (carrier i \ kept i)) :
    FiniteRegionTiling P (whole \ (reserves ∪ I.biUnion kept)) := by
  have hES : ∀ i ∈ I, carrier i ⊆ whole \ reserves := by
    intro i hi u hu
    exact Finset.mem_sdiff.mpr ⟨hin i hi hu, fun hr => Finset.disjoint_left.mp (hclear i hi) hu hr⟩
  have hsdiff (U : Finset (Site d)) : (whole \ reserves) \ U = whole \ (reserves ∪ U) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have ht := finiteRegionTiling_punctures_of_enclosures (whole \ reserves) I carrier kept
    hES hkeep hdis (by rwa [hsdiff]) hinside
  rwa [hsdiff] at ht

end ContinuousRectangleTilings.TypedParticle
