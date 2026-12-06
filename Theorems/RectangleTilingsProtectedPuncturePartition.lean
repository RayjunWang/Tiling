import Theorems.RectangleTilingsAttachExteriorCharts
import Theorems.RectangleTilingsPuncturedBackground

/-! Exact raw physical punctures under enclosure and wrapper attachment. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem protected_enclosure_partition {d : ℕ} {ι : Type*}
    (B W : Finset (Site d)) (I : Finset ι) (E R : ι → Finset (Site d))
    (hES : ∀ r ∈ I, E r ⊆ B \ W) (hRE : ∀ r ∈ I, R r ⊆ E r)
    (hPair : (I : Set ι).PairwiseDisjoint E) :
    (B \ (W ∪ I.biUnion E)) ∪ (I.biUnion fun r => E r \ R r) = B \ (W ∪ I.biUnion R) := by
  classical
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨huB, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hNo (Finset.mem_union_left _ hu)
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hRE r hr hu⟩))
    · obtain ⟨r, hr, huRegion⟩ := Finset.mem_biUnion.mp h
      obtain ⟨huE, huR⟩ := Finset.mem_sdiff.mp huRegion
      have huBW := Finset.mem_sdiff.mp (hES r hr huE)
      refine Finset.mem_sdiff.mpr ⟨huBW.1, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact huBW.2 hu
      · obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
        by_cases he : r = t
        · subst t
          exact huR hut
        · exact Finset.disjoint_left.mp (hPair hr ht he) huE (hRE t ht hut)
  · intro h
    obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
    by_cases he : u ∈ I.biUnion E
    · obtain ⟨r, hr, huE⟩ := Finset.mem_biUnion.mp he
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr
        ⟨huE, fun huR => hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, huR⟩))⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨huB, fun hu => (Finset.mem_union.mp hu).elim
        (fun huW => hNo (Finset.mem_union_left _ huW)) he⟩

theorem protected_enclosure_parts_disjoint {d : ℕ} {ι : Type*}
    (B W : Finset (Site d)) (I : Finset ι) (E R : ι → Finset (Site d)) :
    Disjoint (B \ (W ∪ I.biUnion E)) (I.biUnion fun r => E r \ R r) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨r, hr, (Finset.mem_sdiff.mp hv).1⟩))

/-- The target bottom and top ports remain their original literal sets.
The wrapper and its exterior join to fill the whole projected domain;
foreign carriers are retained in their actual positions. -/
theorem physical_ports_partition {d : ℕ} (B W ports foreign : Finset (Site d))
    (hW : W ⊆ B) (hPorts : ports ⊆ W) (hClear : Disjoint W foreign) :
    (W \ ports) ∪ (B \ (W ∪ foreign)) = B \ (ports ∪ foreign) := by
  classical
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨huW, huP⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨hW huW, fun hu => (Finset.mem_union.mp hu).elim huP
        (fun huF => Finset.disjoint_left.mp hClear huW huF)⟩
    · obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨huB, fun hu => (Finset.mem_union.mp hu).elim
        (fun huP => hNo (Finset.mem_union_left _ (hPorts huP)))
        (fun huF => hNo (Finset.mem_union_right _ huF))⟩
  · intro h
    obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
    by_cases huW : u ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨huW, fun huP => hNo (Finset.mem_union_left _ huP)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huB, fun hu =>
        (Finset.mem_union.mp hu).elim huW (fun huF => hNo (Finset.mem_union_right _ huF))⟩)

theorem FiniteRegionTiling.attach_physical_ports {d : ℕ} {P : Finset (Box d)}
    {B W ports foreign : Finset (Site d)} (hW : W ⊆ B) (hPorts : ports ⊆ W)
    (hClear : Disjoint W foreign) (hInside : FiniteRegionTiling P (W \ ports))
    (hOutside : FiniteRegionTiling P (B \ (W ∪ foreign))) :
    FiniteRegionTiling P (B \ (ports ∪ foreign)) := by
  rw [← physical_ports_partition B W ports foreign hW hPorts hClear]
  apply hInside.union hOutside
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hu).1)

end ContinuousRectangleTilings
