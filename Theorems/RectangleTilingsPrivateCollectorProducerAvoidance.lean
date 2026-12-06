import Theorems.RectangleTilingsPositivePrivateCollector

/-! The actual private collector avoids its incoming filled producers.
At the own source, literal one-sided normal geometry replaces the global
foreign-gap hypothesis; every other piece uses the selected registry. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

theorem SelectedPlacement.arena_disjoint_registeredProducers {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (hOwnSide : ∀ i, (R (own i)).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R (own i)).lower 0) :
    Disjoint (arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY)
      (J.biUnion fun r => (R r).finsetCells) := by
  classical
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (S.sourceInside i j).2.1
  rw [arena_eq mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY hT S.sourceX]
  apply Finset.disjoint_left.mpr
  intro u hu hr
  obtain ⟨r, hr, hR⟩ := Finset.mem_biUnion.mp hr
  rcases Finset.mem_union.mp hu with hCore | hNative
  · exact Finset.disjoint_left.mp (S.core_protected r hr) hCore hR
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hNative
    by_cases he : r = own i
    · subst r
      obtain ⟨hl, hh, _⟩ := (mem_tailPrismCells _ _ _ u).mp hi
      have hR0 := ((R (own i)).mem_finsetCells_iff u).mp hR 0
      rcases hOwnSide i with hs | hs <;> omega
    · exact Finset.disjoint_left.mp (S.native.localArena_protected i (Finset.mem_univ _) r hr he) hi hR

theorem SelectedPlacement.arena_disjoint_producerFamily {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (hOwnSide : ∀ i, (R (own i)).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R (own i)).lower 0)
    (producer : κ → Finset (Site 3)) (hOwn : ∀ i, own i ∈ J)
    (hProducer : ∀ i, producer i ⊆ (R (own i)).finsetCells) :
    Disjoint (arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY)
      (Finset.univ.biUnion producer) := by
  apply (S.arena_disjoint_registeredProducers hOwnSide).mono_right
  intro u hu
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨own i, hOwn i, hProducer i hi⟩

theorem SelectedPlacement.arena_normal_range {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (hSource : ∀ i, lower ≤ start i ∧ start i + (height i : ℤ) ≤ upper) :
    ∀ u ∈ arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY,
      lower ≤ u 0 ∧ u 0 < upper := by
  classical
  have hl : lower ≤ level := by have h := S.commonLower; omega
  have hh : level + (length : ℤ) ≤ upper := by have h := S.commonUpper; omega
  intro u hu
  rw [arena_eq mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY
    (fun i j => (S.sourceInside i j).2.1) S.sourceX] at hu
  rcases Finset.mem_union.mp hu with hCore | hNative
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hCore
    cases v with
    | inl i =>
      change u ∈ (tailPrismBox (columnStart start level i) (columnHeight start height level length i) (SparseDetours.square mesh (q i))).finsetCells at hv
      rw [← tailPrismCells_box] at hv
      obtain ⟨hlo, hhi, _⟩ := (mem_tailPrismCells _ _ _ u).mp hv
      rw [columnHeight_cast] at hhi
      change min (start i) level ≤ u 0 at hlo
      have hs := hSource i
      dsimp only [columnStart, columnFinish] at hhi
      omega
    | inr v =>
      cases v with
      | inl i =>
        change u ∈ (tailPrismBox level length (PrivateColumnComb.stem mesh (q i) spineY)).finsetCells at hv
        rw [← tailPrismCells_box] at hv
        have hn := (mem_tailPrismCells _ _ _ u).mp hv
        exact ⟨hl.trans hn.1, hn.2.1.trans_le hh⟩
      | inr v =>
        change u ∈ (tailPrismBox level length (PrivateColumnComb.spine mesh (leftEdge B margin) (rightEdge B margin) spineY)).finsetCells at hv
        rw [← tailPrismCells_box] at hv
        have hn := (mem_tailPrismCells _ _ _ u).mp hv
        exact ⟨hl.trans hn.1, hn.2.1.trans_le hh⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hNative
    obtain ⟨hlo, hhi, _⟩ := (mem_tailPrismCells _ _ _ u).mp hi
    exact ⟨(hSource i).1.trans hlo, hhi.trans_le (hSource i).2⟩

theorem SelectedPlacement.arena_disjoint_externalNormalFamily {κ ι τ : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (hSource : ∀ i, lower ≤ start i ∧ start i + (height i : ℤ) ≤ upper)
    (I : Finset τ) (cap : τ → HalfOpenLatticeBox 3)
    (hCap : ∀ p ∈ I, (cap p).upper 0 ≤ lower ∨ upper ≤ (cap p).lower 0) :
    Disjoint (arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY)
      (I.biUnion fun p => (cap p).finsetCells) := by
  apply Finset.disjoint_left.mpr
  intro u hu hc
  obtain ⟨p, hp, hCell⟩ := Finset.mem_biUnion.mp hc
  have hn := S.arena_normal_range hSource u hu
  have hb := ((cap p).mem_finsetCells_iff u).mp hCell 0
  rcases hCap p hp with h | h <;> omega

end ContinuousRectangleTilings.PrivateWrapper
