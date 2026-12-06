import Theorems.RectangleTilingsPrivateColumnDeparture
import Theorems.RectangleTilingsAttachExteriorCharts

/-! The literal native-free remainder has one bounded fat comb chart. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

theorem SelectedPlacement.exists_remainderChart {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j) (hLength : a ≤ length) (hGap : a ≤ gap) :
    ∃ A : ExteriorFatChart a
        (arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY \
          Finset.univ.biUnion (localArena a T q y start height)),
      ∃ mark : κ → Fin A.count, Function.Injective mark ∧ A.count ≤ 2 * N + 1 ∧
        ∀ i, A.cell (mark i) =
          tailPrismBox (columnStart (fun k => departure (start k) (height k) level length) level i)
            (columnHeight (fun k => departure (start k) (height k) level length) (fun _ => 0) level length i)
            (SparseDetours.square a (q i)) := by
  classical
  let dep := fun i => departure (start i) (height i) level length
  let cstart := columnStart dep level
  let cheight := columnHeight dep (fun _ => 0) level length
  let C := PrivateColumnComb.cell a q cstart cheight level length (leftEdge B margin) (rightEdge B margin) spineY
  have hNormal := column_contains_common dep (fun _ => 0) level length
  have hWidth : (a : ℤ) ≤ rightEdge B margin - leftEdge B margin := by
    have hh := S.columnRoom 0
    dsimp [rightEdge, leftEdge]
    omega
  have hX : ∀ i, leftEdge B margin ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ rightEdge B margin := by
    intro i
    have hh := S.native.columns i (Finset.mem_univ _) 0
    dsimp [leftEdge, rightEdge]
    omega
  have hY : ∀ i, q i 1 + (a : ℤ) + a ≤ spineY ∨ spineY + (a : ℤ) + a ≤ q i 1 := by
    intro i
    have hh := S.spineColumns i
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hY0 : ∀ i, q i 1 + (a : ℤ) ≤ spineY ∨ spineY + (a : ℤ) ≤ q i 1 := by
    intro i
    rcases hY i with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hPair : Pairwise fun i k => q i 0 + (a : ℤ) ≤ q k 0 ∨ q k 0 + (a : ℤ) ≤ q i 0 := by
    intro i k hik
    have hh := S.native.columnPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik 0
    rcases hh with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hFat := PrivateColumnComb.cells_fat a q cstart cheight level length (leftEdge B margin)
    (rightEdge B margin) spineY hLength hNormal hWidth hY
  have hDisjoint := PrivateColumnComb.cells_disjoint a q cstart cheight level length (leftEdge B margin)
    (rightEdge B margin) spineY hPair hY0
  have hConnected := PrivateColumnComb.connected a q cstart cheight level length (leftEdge B margin)
    (rightEdge B margin) spineY hLength hNormal hX hY0
  let e : Fin (Fintype.card (PrivateColumnComb.Index κ)) ≃ PrivateColumnComb.Index κ :=
    (Fintype.equivFin _).symm
  let cell := fun v => C (e v)
  have hCover : (Finset.univ.biUnion fun v => (cell v).finsetCells) =
      coreArena a q dep (fun _ => 0) level length (leftEdge B margin) (rightEdge B margin) spineY := by
    ext x
    simp only [coreArena, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, by
      simpa only [cell, Equiv.apply_symm_apply] using hv⟩⟩
  have hPaths (v) : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent a (cell u) (cell v))
      (e.symm (.inr (.inr ()))) v := by
    have hp : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent a (cell u) (cell v))
        (e.symm (.inr (.inr ()))) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun _ _ h => by
        simpa only [cell, Equiv.apply_symm_apply] using h) (hConnected (e v))
    simpa only [Equiv.symm_apply_apply] using hp
  let A : ExteriorFatChart a
      (arena a T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY \
        Finset.univ.biUnion (localArena a T q y start height)) :=
    ⟨_, cell, e.symm (.inr (.inr ())), hCover.trans (S.arena_sdiff_native hT).symm,
      (fun v w hvw => by
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact Finset.disjoint_left.mp (hDisjoint (fun he => hvw (e.injective he)))
          (((cell v).mem_finsetCells_iff x).mpr hx) (((cell w).mem_finsetCells_iff x).mpr hy)),
      (fun v j => hFat (e v) j), hPaths⟩
  refine ⟨A, (fun i => e.symm (.inl i)), ?_, ?_, ?_⟩
  · intro i k he
    exact Sum.inl.inj (e.symm.injective he)
  · change Fintype.card (PrivateColumnComb.Index κ) ≤ 2 * N + 1
    rw [PrivateColumnComb.index_card]
    have hh := S.nativeCount
    omega
  · intro i
    change C (e (e.symm (.inl i))) = _
    rw [Equiv.apply_symm_apply]
    rfl

end ContinuousRectangleTilings.PrivateWrapper
