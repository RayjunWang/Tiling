import Theorems.RectangleTilingsPeriodicProcessorDomain
import Theorems.RectangleTilingsProjectedRodExterior

/-! A positive phase processor from its actual per-slice rod geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
noncomputable section

namespace ContinuousRectangleTilings

/-- The processor needs only literal endpoint-grid geometry on its
actual slices. Connectedness, projected balance and all positive
fillings follow from the real carriers and the exact stream charge. -/
theorem TwoAxisCondition.exists_endpointGridPhaseProcessor_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (N : ℕ) :
    ∃ fat : ℕ, 0 < fat ∧
      ∀ {κ ι : Type} (M n : ℕ) (hMpos : 0 < M)
      (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (start : ℤ) (B : HalfOpenLatticeBox 3)
      (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (H : ι → HalfOpenLatticeBox 3),
      (∀ j, B.lower j ≤ B.upper j) → (∃ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ p ∈ I, ∃ j, (M : ℤ) ∣ (H p).upper j - (H p).lower j) →
      (∀ p ∈ I, lower p ≡ start [ZMOD (M : ℤ)]) →
      (∀ p ∈ I, lower p + (width p : ℤ) ≡ start [ZMOD (M : ℤ)]) →
      ∀ (S : Finset κ) (normal : κ → Fin 4) (lo : κ → ℤ) (len : κ → ℕ) (F : κ → HalfOpenLatticeBox 3),
      (∀ p ∈ S, M ∣ len p) →
      ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion (normal p) (lo p) (len p) (F p).finsetCells) →
      finiteRegionCharge P (S.biUnion fun p => extrudedRegion (normal p) (lo p) (len p) (F p).finsetCells) = 0 →
      let z (k : ℕ) := start + ((k * M : ℕ) : ℤ)
      let active (k : ℕ) := I.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)
      let phase := S.filter fun p => normal p = i ∧ lo p ≡ start [ZMOD (M : ℤ)]
      let receiving (k : ℕ) := phase.filter fun p => lo p ≤ z k ∧ z k < lo p + (len p : ℤ)
      let obstacles (k : ℕ) := (active k).disjSum (receiving k)
      let boxes : ι ⊕ κ → HalfOpenLatticeBox 3 := Sum.elim H F
      (∀ k < n, (∀ p ∈ obstacles k, (boxes p).IsNestedIn B) ∧
        (∀ p ∈ obstacles k, ∀ j, (boxes p).lower j < (boxes p).upper j) ∧
        (∀ p ∈ obstacles k, ProjectedRodExterior.NonspanningTwo B (boxes p)) ∧
        ((obstacles k : Set (ι ⊕ κ)).Pairwise fun p q => (boxes p).SeparatedBy (boxes q) 1) ∧
        ∃ levels : Fin 3 → Finset ℤ,
          (∀ j, (levels j).card ≤ N) ∧
          (∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j) ∧
          (∀ p ∈ obstacles k, ∀ j, (boxes p).lower j ∈ levels j ∧ (boxes p).upper j ∈ levels j) ∧
          (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x)) →
      let stationary := I.biUnion fun p => extrudedRegion i (lower p) (width p) (H p).finsetCells
      let targets := phase.biUnion fun p => extrudedRegion i (lo p) (len p) (F p).finsetCells
      FiniteRegionTiling P (extrudedRegion i start (n * M) B.finsetCells \ (stationary ∪ targets)) := by
  classical
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  have hQ := hP.deleteAxisPalette i
  obtain ⟨fat, hFat, hFill⟩ := hQ.exists_positiveSeparatedRodExterior_of_endpointGrid_three N
  refine ⟨fat, hFat, ?_⟩
  intro κ ι M n hMpos hM start B I lower width H hOrdered hBasePeriod hOldPeriod hLo hHi
    S normal lo len F hLen hDisjoint hCharge z active phase receiving obstacles boxes geo stationary targets
  have hMQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ M := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (i.succAbove j)
  let old (k : ℕ) := (active k).biUnion fun p => (H p).finsetCells
  let new (k : ℕ) := (receiving k).biUnion fun p => (F p).finsetCells
  have hUnion (k : ℕ) : (obstacles k).biUnion (fun p => (boxes p).finsetCells) = old k ∪ new k := by
    ext u
    simp only [old, new, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hu⟩
      cases p with
      | inl p => exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      | inr p => exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
      · exact ⟨Sum.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩
  have hSub (k : ℕ) (hk : k < n) : new k ⊆ B.finsetCells \ old k := by
    intro u hu
    obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp hu
    have hRight : Sum.inr p ∈ obstacles k := Finset.inr_mem_disjSum.mpr hp
    refine Finset.mem_sdiff.mpr ⟨((geo k hk).1 (Sum.inr p) hRight).finsetCells_subset hp', ?_⟩
    intro hv
    obtain ⟨q, hq, hq'⟩ := Finset.mem_biUnion.mp hv
    have hLeft : Sum.inl q ∈ obstacles k := Finset.inl_mem_disjSum.mpr hq
    have h := (geo k hk).2.2.2.1 hLeft hRight (by simp)
    exact Finset.disjoint_left.mp (h.disjoint_finsetCells (by decide)) hq' hp'
  have hZero (k : ℕ) (hk : k < n) : finiteRegionCharge Q (B.finsetCells \ old k) = 0 := by
    apply hQ.periodicProcessorDomain_zero_three M hMQ B (active k) H hOrdered hBasePeriod
    · exact fun p hp => (geo k hk).1 (Sum.inl p) (Finset.inl_mem_disjSum.mpr hp)
    · exact fun p hp => hOldPeriod p (Finset.mem_filter.mp hp).1
    · intro p hp q hq hn
      have h := (geo k hk).2.2.2.1 (Finset.inl_mem_disjSum.mpr hp) (Finset.inl_mem_disjSum.mpr hq)
        (fun he => hn (Sum.inl.inj he))
      exact h.disjoint_finsetCells (by decide)
  have hT (k : ℕ) (hk : k < n)
      (hz : finiteRegionCharge Q ((B.finsetCells \ old k) \ new k) = 0) :
      FiniteRegionTiling Q ((B.finsetCells \ old k) \ new k) := by
    obtain ⟨hFit, hPos, hNonspan, hSep, levels, hCount, hB, hBoxes, hSpace⟩ := geo k hk
    have hRegion : cohortCommonExterior B (obstacles k) boxes = (B.finsetCells \ old k) \ new k := by
      unfold cohortCommonExterior
      rw [hUnion]
      exact (sdiff_sdiff _ _ _).symm
    rw [← hRegion] at hz ⊢
    exact hFill (obstacles k) B boxes levels hFit hPos hNonspan hSep hCount hB hBoxes hSpace hz
  exact hP.commonTransport_phaseStrip_positive i M n hMpos hM start B.finsetCells I lower width
    (fun p => (H p).finsetCells) hLo hHi S normal lo len (fun p => (F p).finsetCells)
    hLen hDisjoint hCharge hSub hZero hT

end ContinuousRectangleTilings
