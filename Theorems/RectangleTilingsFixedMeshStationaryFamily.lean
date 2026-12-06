import Theorems.RectangleTilingsFixedMeshRodGridReadback
import Theorems.RectangleTilingsForeignPaddingSeparation
import Theorems.RectangleTilingsRefineStageReserves

/-! Simultaneously round the actual stationary footprints for one fixed slice mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings

/-- The clearance lost to rounding is fixed before the number of rods.
The positive shell restores the union of original literal rods, rather
than a modification or abbreviation of their individual footprints. -/
theorem TwoAxisCondition.exists_uniform_fixedMeshStationaryFamily_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ mesh : ℕ, 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A source destination : HalfOpenLatticeBox 3) (movie : Fin 4) (target : Fin 3)
      (gridPhase : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ)
      (bound gap targetGap nativeGap : ℕ),
    let growth := C + 2 * mesh
    ∀ {ι κ : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (own helper : ι → Fin 3)
      (J : Finset κ) (native : κ → HalfOpenLatticeBox 3),
    C ≤ height → (M : ℕ) ∣ height →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    (∀ p ∈ I, (R p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (C : ℤ) ≤ (R p).upper j - (R p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (R p).upper (own p) - (R p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ target ∧
      A.lower (helper p) < (R p).lower (helper p) ∧ (R p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ I, ∀ j ≠ target, A.lower j < (R p).lower j ∨ (R p).upper j < A.upper j) →
    (∀ p ∈ I, ∀ j ≠ target,
      ((R p).lower j = A.lower j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ (R p).lower j - A.lower j) ∧
      ((R p).upper j = A.upper j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - (R p).upper j)) →
    (∀ p ∈ I, (R p).lower target < finish ∧ start < (R p).upper target) →
    (∀ p ∈ I, (R p).lower target ≤ start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ (R p).lower target - start) →
    (∀ p ∈ I, finish ≤ (R p).upper target ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ finish - (R p).upper target) →
    ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) ((gap + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, (R p).SeparatedBy source ((targetGap + growth : ℕ) : ℤ) ∧
      (R p).SeparatedBy destination ((targetGap + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (R p).SeparatedBy (native q) ((nativeGap + growth : ℕ) : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max start ((E p).lower target) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish ((E p).upper target) ≡ phase [ZMOD (M : ℤ)] ∧
        ((E p).lower target < start → (E p).lower target = (R p).lower target) ∧
        (finish < (E p).upper target → (E p).upper target = (R p).upper target) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ I, ∀ j ≠ target,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
      (∀ p ∈ I, ∀ j,
        (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ I, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((bound + growth + growth : ℕ) : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (gap : ℤ)) ∧
      (∀ p ∈ I, (E p).SeparatedBy source (targetGap : ℤ) ∧ (E p).SeparatedBy destination (targetGap : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (native q) (nativeGap : ℤ)) ∧
      (I.biUnion fun p => (R p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height
        ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (R p).finsetCells))) := by
  classical
  obtain ⟨C, hC, build⟩ := hP.exists_uniform_fixedMeshStationaryRod_four
  refine ⟨C, hC, ?_⟩
  intro M hM mesh hMesh hMP A source destination movie target gridPhase time height start finish phase bound gap targetGap nativeGap
    growth ι κ I R own helper J native hHeight hPeriod hStart hFinish hOrder hPhaseL hPhaseU hNest hWidth
    hOwn hShort hHelper hLateral hWall hMeet hLo hHi hApart hTargets hNative
  have each (p : ↥I) := build M hM mesh hMesh hMP A (R p) movie (own p) target (helper p) gridPhase time height start finish phase
    (hHelper p p.property).1 (hHelper p p.property).2.1 (hNest p p.property) (hWidth p p.property) (hOwn p p.property)
    hHeight hPeriod (hWall p p.property) (hHelper p p.property).2.2.1 (hHelper p p.property).2.2.2
    hStart hFinish hOrder hPhaseL hPhaseU (hMeet p p.property).1 (hMeet p p.property).2
    (hLo p p.property) (hHi p p.property)
  choose rounded hRounded using each
  let E (p : ι) := if hp : p ∈ I then rounded ⟨p, hp⟩ else R p
  have e (p : ι) (hp : p ∈ I) : E p = rounded ⟨p, hp⟩ := dif_pos hp
  have hAt (p : ι) (hp : p ∈ I) := hRounded ⟨p, hp⟩
  have hInner (p : ι) (hp : p ∈ I) : (R p).IsNestedIn (E p) := by
    rw [e p hp]
    exact (hAt p hp).1
  have hOuter (p : ι) (hp : p ∈ I) : (E p).IsNestedIn A := by
    rw [e p hp]
    exact (hAt p hp).2.1
  have hGrow (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ) := by
    rw [e p hp]
    obtain ⟨_, _, _, _, _, _, _, _, hG, _⟩ := hAt p hp
    exact hG j
  have hGrowLe (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (R p).lower j - (E p).lower j ≤ (growth : ℤ) ∧ (E p).upper j - (R p).upper j ≤ (growth : ℤ) :=
    ⟨(hGrow p hp j).1.le, (hGrow p hp j).2.le⟩
  have hGrid (p : ι) (hp : p ∈ I) := by
    obtain ⟨_, _, _, _, _, _, _, hG, _, _⟩ := hAt p hp
    exact hG
  have hNonspan (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ target) :
      A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j := by
    rw [e p hp]
    have hMeshZ := Int.natCast_pos.mpr hMesh
    rcases hLateral p hp j hj with hr | hr
    · have h := (hGrid p hp j hj).1
      rw [if_neg hr.ne'] at h
      exact Or.inl (by have hm := h.2.1; omega)
    · have h := (hGrid p hp j hj).2
      rw [if_neg hr.ne] at h
      exact Or.inr (by have hm := h.2.1; omega)
  have hPairs : (I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (gap : ℤ) := by
    intro p hp q hq hne
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (hGrowLe p hp) (hGrowLe q hq)
    simpa only [Nat.cast_add] using hApart hp hq hne
  have hProtect (p : ι) (hp : p ∈ I) (D : HalfOpenLatticeBox 3) (margin : ℕ)
      (hD : (R p).SeparatedBy D ((margin + growth : ℕ) : ℤ)) : (E p).SeparatedBy D (margin : ℤ) := by
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetC := 0) _ (hGrowLe p hp)
      (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
    simpa only [Nat.cast_add, add_zero] using hD
  refine ⟨E, ?_, ?_, ?_, hGrow, ?_, hPairs, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [e p hp]
    obtain ⟨hN, hA, hl, hu, hCL, hCU, hPr, _, _, _⟩ := hAt p hp
    exact ⟨hN, hA, hl, hu, hCL, hCU, hPr⟩
  · intro p hp j hj
    obtain ⟨hl, hu⟩ := fixedMeshRod_grid_readback A (R p) (rounded ⟨p, hp⟩) target gridPhase mesh (hGrid p hp) j hj
    exact ⟨(e p hp).symm ▸ hl, (e p hp).symm ▸ hu, hNonspan p hp j hj⟩
  · intro p hp
    have axes : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i := by decide
    obtain ⟨j, k, hjk, hj, hk⟩ := axes target
    exact ⟨j, k, hjk, hNonspan p hp j hj, hNonspan p hp k hk⟩
  · intro p hp j hj
    have hg := hGrow p hp j
    have hw := hShort p hp j hj
    push_cast
    omega
  · exact fun p hp => ⟨hProtect p hp source targetGap (hTargets p hp).1,
      hProtect p hp destination targetGap (hTargets p hp).2⟩
  · exact fun p hp q hq => hProtect p hp (native q) nativeGap (hNative p hp q hq)
  · exact Finset.biUnion_mono (fun p hp => (hInner p hp).finsetCells_subset)
  · rw [extrudedRegion_sdiff_set, extrudedRegion_biUnion, extrudedRegion_biUnion]
    apply FiniteRegionTiling.biUnion_relative I
    · intro p hp q hq hne
      exact extrudedRegion_disjoint movie time height ((hPairs hp hq hne).disjoint_finsetCells (Int.natCast_nonneg _))
    · intro p hp x hx
      rw [mem_extrudedRegion] at hx ⊢
      exact ⟨hx.1, hx.2.1, (hInner p hp).finsetCells_subset hx.2.2⟩
    · intro p hp
      rw [← extrudedRegion_sdiff_set, e p hp]
      obtain ⟨_, _, _, _, _, _, _, _, _, ht⟩ := hAt p hp
      exact ht

theorem TwoAxisCondition.exists_fixedMeshStationaryFamily_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ mesh : ℕ, 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A source destination : HalfOpenLatticeBox 3) (movie : Fin 4) (target : Fin 3)
      (gridPhase : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ)
      (bound gap targetGap nativeGap : ℕ),
    let growth := C + 2 * mesh
    ∀ {ι κ : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (own helper : ι → Fin 3)
      (J : Finset κ) (native : κ → HalfOpenLatticeBox 3),
    C ≤ height → (M : ℕ) ∣ height →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    (∀ p ∈ I, (R p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (C : ℤ) ≤ (R p).upper j - (R p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (R p).upper (own p) - (R p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ target ∧
      A.lower (helper p) < (R p).lower (helper p) ∧ (R p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ I, ∀ j ≠ target, A.lower j < (R p).lower j ∨ (R p).upper j < A.upper j) →
    (∀ p ∈ I, ∀ j ≠ target,
      ((R p).lower j = A.lower j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ (R p).lower j - A.lower j) ∧
      ((R p).upper j = A.upper j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - (R p).upper j)) →
    (∀ p ∈ I, (R p).lower target < finish ∧ start < (R p).upper target) →
    (∀ p ∈ I, (R p).lower target ≤ start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ (R p).lower target - start) →
    (∀ p ∈ I, finish ≤ (R p).upper target ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ finish - (R p).upper target) →
    ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) ((gap + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, (R p).SeparatedBy source ((targetGap + growth : ℕ) : ℤ) ∧
      (R p).SeparatedBy destination ((targetGap + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (R p).SeparatedBy (native q) ((nativeGap + growth : ℕ) : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max start ((E p).lower target) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish ((E p).upper target) ≡ phase [ZMOD (M : ℤ)] ∧
        ((E p).lower target < start → (E p).lower target = (R p).lower target) ∧
        (finish < (E p).upper target → (E p).upper target = (R p).upper target) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ I, ∀ j ≠ target,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
      (∀ p ∈ I, ∀ j,
        (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ I, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((bound + growth + growth : ℕ) : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (gap : ℤ)) ∧
      (∀ p ∈ I, (E p).SeparatedBy source (targetGap : ℤ) ∧ (E p).SeparatedBy destination (targetGap : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (native q) (nativeGap : ℤ)) ∧
      (I.biUnion fun p => (R p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height
        ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (R p).finsetCells))) := by
  obtain ⟨C, hC, solve⟩ := hP.exists_uniform_fixedMeshStationaryFamily_four
  exact ⟨C, hC, solve M hM⟩

end ContinuousRectangleTilings
