import Theorems.RectangleTilingsPrivateWrapperPlacement

/-! Disjoint cells and exact marked-port residuals of selected wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes

theorem localArena_mem_piece {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (i : κ) {u : Site 3}
    (hu : u ∈ localArena a T q y start height i) :
    ∃ k : Fin 3, u ∈ (tailPrismBox (start i) (height i) (piece a (T i) (q i) (y i) k)).finsetCells := by
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn.2.2
  refine ⟨k, ?_⟩
  rw [← tailPrismCells_box]
  exact (mem_tailPrismCells _ _ _ u).mpr ⟨hn.1, hn.2.1, hk⟩

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.local_disjoint
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    Pairwise fun i k => Disjoint (localArena a T q y start height i) (localArena a T q y start height k) := by
  intro i k hik
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨s, hs⟩ := localArena_mem_piece a T q y start height i hu
  obtain ⟨t, ht⟩ := localArena_mem_piece a T q y start height k hv
  exact Finset.disjoint_left.mp
    ((h.native.localPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik s t).disjoint_finsetCells
      (Int.natCast_nonneg gap)) hs ht

theorem SelectedPlacement.local_foreign_column_disjoint
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (i k : κ) (hik : i ≠ k) :
    Disjoint (localArena a T q y start height i)
      (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY (.inl k)).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hn.2.2
  change u ∈ (tailPrismBox (columnStart start level k) (columnHeight start height level length k) (square a (q k))).finsetCells at hv
  rw [← tailPrismCells_box] at hv
  have hk := (mem_tailPrismCells _ _ _ u).mp hv
  exact Finset.disjoint_left.mp
    ((h.native.escape.foreign i (Finset.mem_univ _) s k (Finset.mem_univ _) (Ne.symm hik)).disjoint_finsetCells
      (Int.natCast_nonneg gap)) hs hk.2.2

theorem SelectedPlacement.cells_disjoint
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j) :
    Pairwise fun v w => Disjoint
      (cell a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY v).finsetCells
      (cell a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY w).finsetCells := by
  apply PrivateWrapper.cells_disjoint a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY
    hT h.sourceX h.local_disjoint h.local_foreign_column_disjoint
  · intro i
    rcases h.commonNative i with hc | hc
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · intro i k hik
    have hc := h.native.columnPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik 0
    rcases hc with hc | hc
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro i
    rcases h.spineColumns i with hc | hc
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem SelectedPlacement.marked_residual_exact
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hOwnIn : ∀ i, own i ∈ J) (hInj : Function.Injective own)
    (hNest : ∀ i, (R (own i)).IsNestedIn (tailPrismBox (start i) (height i) (T i))) :
    arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY \
      Finset.univ.biUnion (fun i => (R (own i)).finsetCells) =
      coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY ∪
        Finset.univ.biUnion (fun i => localArena a T q y start height i \ (R (own i)).finsetCells) := by
  classical
  rw [arena_eq a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY hT h.sourceX]
  apply marked_wrapper_port_residual Finset.univ
    (coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY)
    (localArena a T q y start height) (fun i => (R (own i)).finsetCells)
  · intro i _
    exact native_port_subset_localArena a T q y start height (fun i => R (own i)) hNest i
  · intro i hi k hk hik
    exact h.native.localArena_protected i hi (own k) (hOwnIn k) (fun he => hik (hInj he.symm))
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (h.core_protected (own i) (hOwnIn i)) hu hv

end ContinuousRectangleTilings.PrivateWrapper
