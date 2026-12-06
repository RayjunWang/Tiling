import Theorems.RectangleTilingsLiteralProducerCatalogue

/-! Registry membership is a geometric readback of the literal producer.
It lets the selected spine reuse its actual sparse clearance proofs. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes TerminalEscapePartition SparseDetours
open scoped Classical

theorem LiteralProducer.cells_subset_registry {A : HalfOpenLatticeBox 2} (L : LiteralProducer A) :
    L.cells ⊆ L.registry.biUnion (fun R => R.finsetCells) := by
  intro u hu
  let p : Site 2 := fun k => u k.succ
  have he : liftSite (u 0) p = u := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have hh : p ∈ optionalProducerRegion (L.sliceShape (u 0)) := by
    rw [← L.sliceShape_read]
    exact he.symm ▸ hu
  have hQ : ∃ Q ∈ optionalProducerComponents (L.sliceShape (u 0)), p ∈ Q.cells := by
    cases hs : L.sliceShape (u 0) with
    | none => simp [hs, optionalProducerRegion] at hh
    | some S =>
      exact (S.mem_region_iff p).mp (by simpa only [hs, optionalProducerRegion] using hh)
  obtain ⟨Q, hQ, hp⟩ := hQ
  obtain ⟨R, hR, rfl, hl, hr⟩ := L.sliceShape_components (u 0) Q hQ
  have hMem := (mem_liftSite_box R (u 0) p).mpr ⟨hl, hr, hp⟩
  exact Finset.mem_biUnion.mpr ⟨R, hR, he ▸ hMem⟩

theorem literalProducer_finset_partition_guards {A : HalfOpenLatticeBox 2} {κ ι : Type} [Fintype κ]
    (producer : κ → LiteralProducer A) (J : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (outsideIndex : Finset ι) (arena : Finset (Site 3)) (g : ℤ) (hg : 0 ≤ g)
    (hReg : ∀ i Q, Q ∈ (producer i).registry → ∃ r ∈ J, R r = Q)
    (hArena : Disjoint arena (J.biUnion fun r => (R r).finsetCells))
    (hForeign : ∀ i Q, Q ∈ (producer i).registry →
      ∀ r ∈ outsideIndex, Q.SeparatedBy (R r) g)
    (hPair : ∀ i j, i ≠ j → ∀ Q ∈ (producer i).registry, ∀ U ∈ (producer j).registry,
      Q.SeparatedBy U g)
    (hSub : outsideIndex ⊆ J) :
    let family := Finset.univ.biUnion (fun i => (producer i).cells)
    let outside := outsideIndex.biUnion (fun r => (R r).finsetCells)
    Disjoint arena family ∧ Disjoint (arena ∪ family) outside ∧
      Pairwise (fun i j => Disjoint (producer i).cells (producer j).cells) := by
  intro family outside
  have hFamily : family ⊆ J.biUnion (fun r => (R r).finsetCells) := by
    intro u hu
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨Q, hQ, huQ⟩ := Finset.mem_biUnion.mp ((producer i).cells_subset_registry hu)
    obtain ⟨r, hr, he⟩ := hReg i Q hQ
    exact Finset.mem_biUnion.mpr ⟨r, hr, he.symm ▸ huQ⟩
  have hOutside : outside ⊆ J.biUnion (fun r => (R r).finsetCells) := by
    intro u hu
    obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨r, hSub hr, hu⟩
  have hForeignCells : Disjoint family outside := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨Q, hQ, hu⟩ := Finset.mem_biUnion.mp ((producer i).cells_subset_registry hu)
    exact Finset.disjoint_left.mp ((hForeign i Q hQ r hr).disjoint_finsetCells hg) hu hv
  refine ⟨hArena.mono_right hFamily, Finset.disjoint_union_left.mpr ⟨hArena.mono_right hOutside, hForeignCells⟩, ?_⟩
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro u hi hj
  obtain ⟨Q, hQ, hi⟩ := Finset.mem_biUnion.mp ((producer i).cells_subset_registry hi)
  obtain ⟨U, hU, hj⟩ := Finset.mem_biUnion.mp ((producer j).cells_subset_registry hj)
  exact Finset.disjoint_left.mp ((hPair i j hij Q hQ U hU).disjoint_finsetCells hg) hi hj

end ContinuousRectangleTilings

