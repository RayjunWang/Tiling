import Theorems.RectangleTilingsActualPositiveSingleMove
import Theorems.RectangleTilingsSingleMoveOriginalGrid
import Theorems.RectangleTilingsFixedMeshStationaryFamily

/-! Choose one count-independent periodic mesh, then the actual source
phase, then the native geometry and the positive stationary enlargement.
The literal E-minus-raw shell is constructed, never a caller callback. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem exists_commonPeriodicSingleMoveGrid (period bound : ℕ) (hPeriod : 0 < period)
    (mesh depth : Fin 3 → ℕ) :
    ∃ gridMesh : ℕ, 0 < gridMesh ∧ period ∣ gridMesh ∧
      ∀ i, mesh i ≤ gridMesh ∧ twoWindowGridPhaseWidth period bound (depth i) ≤ gridMesh := by
  let need := (Finset.univ.sup mesh) +
    (Finset.univ.sup fun i : Fin 3 => twoWindowGridPhaseWidth period bound (depth i)) + 1
  let gridMesh := period * need
  have hNeed : 0 < need := by dsimp only [need]; omega
  have hGrowth : need ≤ gridMesh := by
    have h := Nat.mul_le_mul_right need (show 1 ≤ period from hPeriod)
    simpa only [one_mul] using h
  refine ⟨gridMesh, Nat.mul_pos hPeriod hNeed, dvd_mul_right _ _, ?_⟩
  intro i
  have hm := Finset.le_sup (f := mesh) (Finset.mem_univ i)
  have hd := Finset.le_sup (f := fun i : Fin 3 => twoWindowGridPhaseWidth period bound (depth i)) (Finset.mem_univ i)
  change twoWindowGridPhaseWidth period bound (depth i) ≤
    Finset.univ.sup (fun i : Fin 3 => twoWindowGridPhaseWidth period bound (depth i)) at hd
  dsimp only [need] at hGrowth
  exact ⟨by omega, by omega⟩

theorem TwoAxisCondition.exists_uniform_sourcePhasedFixedMeshContinuingFamily_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ mesh : ℕ, 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A source destination : HalfOpenLatticeBox 3) (movie : Fin 4) (target : Fin 3)
      (residue : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ)
      (bound sourceBound depth : ℕ),
    twoWindowGridPhaseWidth M sourceBound depth ≤ mesh →
    (∀ j ≠ target, (mesh : ℤ) ≤ A.upper j - A.lower j) →
    (∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ target, R.upper j - R.lower j ≤ (sourceBound : ℤ)) →
    (∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ target, A.lower j + (depth : ℤ) ≤ R.lower j ∧ R.upper j + (depth : ℤ) ≤ A.upper j) →
    let e := phaseMovieFirstEquiv movie target
    let f := phaseLateralEquiv movie target e (phaseMovieFirstEquiv_spec movie target)
    let plane := phaseLateralBox A target f
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
      (∀ j : Fin 2, basePhase (target.succAbove (f j)) = planePhase j) ∧
      (∀ j ≠ target, 0 ≤ basePhase j ∧ basePhase j < (mesh : ℤ) ∧
        basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
      (∀ b : Bool, let R := if b then destination else source
        ∀ j ≠ target, ∀ cut, cut ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh →
          cut ≤ R.lower j - (depth : ℤ) ∨ R.upper j + (depth : ℤ) ≤ cut) ∧
      (∀ X : HalfOpenLatticeBox 3, ∀ j : Fin 2,
        let k := target.succAbove (f j)
        let cuts := wallTrimmedGridCuts (plane.lower j) (plane.upper j) (planePhase j) mesh
        ((phaseLateralBox X target f).lower j ∈ cuts ↔
          X.lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) mesh) ∧
        ((phaseLateralBox X target f).upper j ∈ cuts ↔
          X.upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) mesh)) ∧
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
    ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) ((1 + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, (R p).SeparatedBy source ((1 + growth : ℕ) : ℤ) ∧
      (R p).SeparatedBy destination ((1 + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (R p).SeparatedBy (native q) ((1 + growth : ℕ) : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max start ((E p).lower target) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish ((E p).upper target) ≡ phase [ZMOD (M : ℤ)] ∧
        ((E p).lower target < start → (E p).lower target = (R p).lower target) ∧
        (finish < (E p).upper target → (E p).upper target = (R p).upper target) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ I, ∀ j ≠ target,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
      (∀ p ∈ I, ∀ j,
        (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ I, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((bound + growth + growth : ℕ) : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (1 : ℤ)) ∧
      (∀ p ∈ I, (E p).SeparatedBy source (1 : ℤ) ∧ (E p).SeparatedBy destination (1 : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (native q) (1 : ℤ)) ∧
      (I.biUnion fun p => (R p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height
        ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (R p).finsetCells))) := by
  obtain ⟨C, hC, build⟩ := hP.exists_uniform_fixedMeshStationaryFamily_four
  refine ⟨C, hC, ?_⟩
  intro M hM mesh hMesh hMP A source destination movie target residue time height start finish phase bound sourceBound depth
    hGrid hSpan hWidth hWalls e f plane
  obtain ⟨planePhase, basePhase, hBase, hPhase, hAvoid, hRead⟩ := exists_singleMove_originalBaseGrid
    M mesh sourceBound depth M.pos hGrid movie target A source destination residue hSpan hWidth hWalls
  refine ⟨planePhase, basePhase, hBase, hPhase, hAvoid, hRead, ?_⟩
  exact build M hM mesh hMesh hMP A source destination movie target basePhase time height start finish phase bound 1 1 1

theorem TwoAxisCondition.exists_sourcePhasedFixedMeshContinuingFamily_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ mesh : ℕ, 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A source destination : HalfOpenLatticeBox 3) (movie : Fin 4) (target : Fin 3)
      (residue : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ)
      (bound sourceBound depth : ℕ),
    twoWindowGridPhaseWidth M sourceBound depth ≤ mesh →
    (∀ j ≠ target, (mesh : ℤ) ≤ A.upper j - A.lower j) →
    (∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ target, R.upper j - R.lower j ≤ (sourceBound : ℤ)) →
    (∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ target, A.lower j + (depth : ℤ) ≤ R.lower j ∧ R.upper j + (depth : ℤ) ≤ A.upper j) →
    let e := phaseMovieFirstEquiv movie target
    let f := phaseLateralEquiv movie target e (phaseMovieFirstEquiv_spec movie target)
    let plane := phaseLateralBox A target f
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
      (∀ j : Fin 2, basePhase (target.succAbove (f j)) = planePhase j) ∧
      (∀ j ≠ target, 0 ≤ basePhase j ∧ basePhase j < (mesh : ℤ) ∧
        basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
      (∀ b : Bool, let R := if b then destination else source
        ∀ j ≠ target, ∀ cut, cut ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh →
          cut ≤ R.lower j - (depth : ℤ) ∨ R.upper j + (depth : ℤ) ≤ cut) ∧
      (∀ X : HalfOpenLatticeBox 3, ∀ j : Fin 2,
        let k := target.succAbove (f j)
        let cuts := wallTrimmedGridCuts (plane.lower j) (plane.upper j) (planePhase j) mesh
        ((phaseLateralBox X target f).lower j ∈ cuts ↔
          X.lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) mesh) ∧
        ((phaseLateralBox X target f).upper j ∈ cuts ↔
          X.upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) mesh)) ∧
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
    ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) ((1 + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, (R p).SeparatedBy source ((1 + growth : ℕ) : ℤ) ∧
      (R p).SeparatedBy destination ((1 + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (R p).SeparatedBy (native q) ((1 + growth : ℕ) : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max start ((E p).lower target) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish ((E p).upper target) ≡ phase [ZMOD (M : ℤ)] ∧
        ((E p).lower target < start → (E p).lower target = (R p).lower target) ∧
        (finish < (E p).upper target → (E p).upper target = (R p).upper target) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ I, ∀ j ≠ target,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
      (∀ p ∈ I, ∀ j,
        (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ I, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((bound + growth + growth : ℕ) : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (1 : ℤ)) ∧
      (∀ p ∈ I, (E p).SeparatedBy source (1 : ℤ) ∧ (E p).SeparatedBy destination (1 : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (native q) (1 : ℤ)) ∧
      (I.biUnion fun p => (R p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height
        ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (R p).finsetCells))) := by
  obtain ⟨C, hC, solve⟩ := hP.exists_uniform_sourcePhasedFixedMeshContinuingFamily_four
  exact ⟨C, hC, solve M hM⟩

end ContinuousRectangleTilings
