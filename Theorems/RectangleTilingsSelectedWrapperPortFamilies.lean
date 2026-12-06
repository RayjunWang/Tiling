import Theorems.RectangleTilingsSelectedWrapperGeometry

/-!
# Finite own-hole families in selected native receiver rooms

The marked own obstacle can be a cap or finger. It need not be the hole
itself, nor injectively assigned to native rooms. The literal holes are
an independent finite family contained in each native room.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes

theorem nativeRoom_subset_localArena {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (i : κ) :
    (tailPrismBox (start i) (height i) (T i)).finsetCells ⊆ localArena a T q y start height i := by
  intro u hu
  rw [← tailPrismCells_box] at hu
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  apply (mem_tailPrismCells _ _ _ u).mpr
  exact ⟨hn.1, hn.2.1, piece_subset_cells a (T i) (q i) (y i) 0 (source_mem a (T i) (y i) hn.2.2)⟩

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

/-- Every common core box avoids the full native room, not merely a
chosen own-target box. This includes arbitrary bounded cap/finger hole
families carried in that receiver. -/
theorem SelectedPlacement.core_disjoint_nativeRoom
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (i : κ) :
    Disjoint (coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY)
      (tailPrismBox (start i) (height i) (T i)).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
  have hSep : (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY v).SeparatedBy
      (tailPrismBox (start i) (height i) (T i)) gap := by
    cases v with
    | inl k => exact ⟨1, h.native.terminalClear k (Finset.mem_univ _) i (Finset.mem_univ _) 0⟩
    | inr v =>
      cases v with
      | inl k => exact ⟨0, h.commonNative i⟩
      | inr v => exact ⟨0, h.commonNative i⟩
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg gap)) hu hv

/-- A receiver label may carry any finite collection of literal old
fragments. The native exit intersects the complete inventory in exactly
its own collection, even when several labels share one marked cap. -/
theorem SelectedPlacement.port_family_readback
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (port : κ → Finset (Site 3))
    (hPort : ∀ i, port i ⊆ (tailPrismBox (start i) (height i) (T i)).finsetCells) :
    ∀ i, localArena a T q y start height i ∩ Finset.univ.biUnion port = port i := by
  intro i
  apply marked_local_port_intersection Finset.univ (localArena a T q y start height) port
  · intro k _
    exact (hPort k).trans (nativeRoom_subset_localArena a T q y start height k)
  · intro k _ l _ hkl
    exact (h.local_disjoint hkl).mono_right ((hPort l).trans (nativeRoom_subset_localArena a T q y start height l))
  · exact Finset.mem_univ i

theorem SelectedPlacement.port_family_residual_exact
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (port : κ → Finset (Site 3))
    (hPort : ∀ i, port i ⊆ (tailPrismBox (start i) (height i) (T i)).finsetCells) :
    arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY \ Finset.univ.biUnion port =
      coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY ∪
        Finset.univ.biUnion (fun i => localArena a T q y start height i \ port i) := by
  classical
  rw [arena_eq a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY hT h.sourceX]
  apply marked_wrapper_port_residual Finset.univ
    (coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY)
    (localArena a T q y start height) port
  · intro i _
    exact (hPort i).trans (nativeRoom_subset_localArena a T q y start height i)
  · intro i _ k _ hik
    exact (h.local_disjoint hik).mono_right ((hPort k).trans (nativeRoom_subset_localArena a T q y start height k))
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (h.core_disjoint_nativeRoom i) hu (hPort i hv)

theorem SelectedPlacement.port_families_pairwise_disjoint
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (port : κ → Finset (Site 3))
    (hPort : ∀ i, port i ⊆ (tailPrismBox (start i) (height i) (T i)).finsetCells) :
    Pairwise fun i k => Disjoint (port i) (port k) := by
  intro i k hik
  exact (h.local_disjoint hik).mono
    ((hPort i).trans (nativeRoom_subset_localArena a T q y start height i))
    ((hPort k).trans (nativeRoom_subset_localArena a T q y start height k))

end ContinuousRectangleTilings.PrivateWrapper
