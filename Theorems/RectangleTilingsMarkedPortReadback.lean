import Theorems.RectangleTilingsMarkedNativeEscapes
import Theorems.RectangleTilingsPrivateWrapper

/-! Exact own-port intersections and residuals for marked native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

theorem marked_local_port_intersection {d : ℕ} {κ : Type*} (I : Finset κ)
    (arena port : κ → Finset (Site d))
    (hOwn : ∀ i ∈ I, port i ⊆ arena i)
    (hOther : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (arena i) (port j))
    (i : κ) (hi : i ∈ I) : arena i ∩ I.biUnion port = port i := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨huLocal, huPorts⟩ := Finset.mem_inter.mp hu
    obtain ⟨j, hj, huPort⟩ := Finset.mem_biUnion.mp huPorts
    by_cases he : i = j
    · simpa only [he] using huPort
    · exact (Finset.disjoint_left.mp (hOther i hi j hj he) huLocal huPort).elim
  · intro hu
    exact Finset.mem_inter.mpr ⟨hOwn i hi hu, Finset.mem_biUnion.mpr ⟨i, hi, hu⟩⟩

theorem marked_local_port_residual {d : ℕ} {κ : Type*} (I : Finset κ)
    (arena port : κ → Finset (Site d))
    (hOwn : ∀ i ∈ I, port i ⊆ arena i)
    (hOther : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (arena i) (port j)) :
    I.biUnion (fun i => arena i \ port i) = I.biUnion arena \ I.biUnion port := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨i, hi, huRegion⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨huLocal, huOwn⟩ := Finset.mem_sdiff.mp huRegion
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, huLocal⟩, ?_⟩
    intro hPort
    have he := marked_local_port_intersection I arena port hOwn hOther i hi
    exact huOwn (he ▸ Finset.mem_inter.mpr ⟨huLocal, hPort⟩)
  · intro hu
    obtain ⟨huLocal, huPorts⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp huLocal
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr
      ⟨hui, fun h => huPorts (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)⟩⟩

theorem marked_wrapper_port_residual {d : ℕ} {κ : Type*} (I : Finset κ)
    (core : Finset (Site d)) (arena port : κ → Finset (Site d))
    (hOwn : ∀ i ∈ I, port i ⊆ arena i)
    (hOther : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (arena i) (port j))
    (hCore : Disjoint core (I.biUnion port)) :
    (core ∪ I.biUnion arena) \ I.biUnion port = core ∪ I.biUnion (fun i => arena i \ port i) := by
  classical
  rw [Finset.union_sdiff_distrib, ← marked_local_port_residual I arena port hOwn hOther,
    Finset.sdiff_eq_self_of_disjoint hCore]

theorem marked_ports_pairwise_disjoint {d : ℕ} {κ : Type*} (I : Finset κ)
    (arena port : κ → Finset (Site d))
    (hOwn : ∀ i ∈ I, port i ⊆ arena i)
    (hOther : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (arena i) (port j)) :
    (I : Set κ).PairwiseDisjoint port := by
  intro i hi j hj hij
  exact (hOther i hi j hj hij).mono_left (hOwn i hi)

open TerminalEscapes SparseDetours

theorem native_port_subset_localArena {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (H : κ → HalfOpenLatticeBox 3)
    (hNest : ∀ i, (H i).IsNestedIn (tailPrismBox (start i) (height i) (T i))) (i : κ) :
    (H i).finsetCells ⊆ PrivateWrapper.localArena a T q y start height i := by
  intro u hu
  have hNative : u ∈ (tailPrismBox (start i) (height i) (T i)).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hu ⊢
    intro j
    exact ⟨(hNest i j).1.trans (hu j).1, (hu j).2.trans_le (hNest i j).2.2⟩
  rw [← tailPrismCells_box] at hNative
  have hn := (mem_tailPrismCells _ _ _ u).mp hNative
  apply (mem_tailPrismCells _ _ _ u).mpr
  exact ⟨hn.1, hn.2.1, piece_subset_cells a (T i) (q i) (y i) 0 (source_mem a (T i) (y i) hn.2.2)⟩

namespace RodTerminalEscapes

theorem MarkedEscapeSpec.localArena_protected {κ ι : Type}
    {I : Finset κ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ} {B : HalfOpenLatticeBox 2}
    {N K M width a gap margin : ℕ} {q : κ → Site 2} {y : κ → ℤ}
    (h : MarkedEscapeSpec I J T R normal own start height B N K M width a gap margin q y)
    (i : κ) (hi : i ∈ I) (r : ι) (hr : r ∈ J) (hOther : r ≠ own i) :
    Disjoint (PrivateWrapper.localArena a T q y start height i) (R r).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn.2.2
  have huK : u ∈ (tailPrismBox (start i) (height i) (piece a (T i) (q i) (y i) k)).finsetCells := by
    rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hn.1, hn.2.1, hk⟩
  exact Finset.disjoint_left.mp ((h.localProtected i hi r hr hOther k).disjoint_finsetCells (Int.natCast_nonneg gap)) huK hv

/-- The arena room may overlap its own raw target. Its intersection with
the complete protected target inventory is precisely that own target,
so the phase assembly subtracts the physical set exactly once. -/
theorem MarkedEscapeSpec.own_port_readback {κ ι : Type}
    {I : Finset κ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ} {B : HalfOpenLatticeBox 2}
    {N K M width a gap margin : ℕ} {q : κ → Site 2} {y : κ → ℤ}
    (h : MarkedEscapeSpec I J T R normal own start height B N K M width a gap margin q y)
    (hOwnIn : ∀ i ∈ I, own i ∈ J) (hInj : Function.Injective own)
    (hNest : ∀ i, (R (own i)).IsNestedIn (tailPrismBox (start i) (height i) (T i))) :
    ∀ i ∈ I, PrivateWrapper.localArena a T q y start height i ∩
      I.biUnion (fun j => (R (own j)).finsetCells) = (R (own i)).finsetCells := by
  apply marked_local_port_intersection I (PrivateWrapper.localArena a T q y start height)
    (fun i => (R (own i)).finsetCells)
  · intro i _
    exact native_port_subset_localArena a T q y start height (fun i => R (own i)) hNest i
  · intro i hi j hj hij
    exact h.localArena_protected i hi (own j) (hOwnIn j hj) (fun he => hij (hInj he.symm))

end RodTerminalEscapes
end ContinuousRectangleTilings
