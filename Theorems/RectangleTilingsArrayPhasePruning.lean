import Theorems.RectangleTilingsLiteralArrayStages
import Theorems.RectangleTilingsPhaseWrapperRestore

/-! Remove a phase-zero array prefix or tail by its original tiles. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

def select (A : ArrayBoundary P movie scale) (H : ArrayCarrier P → Prop) [DecidablePred H] :
    ArrayBoundary P movie scale :=
  { A with
    carriers := A.carriers.filter H
    disjoint := fun _ hp _ hq hne => A.disjoint (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne }

theorem positive_zeroPhase_prefix (A : ArrayBoundary P movie scale) (M : ℕ) (start : ℤ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) :
    FiniteRegionTiling P ((A.select fun p => M ∣ A.height p).below start) := by
  classical
  let I := A.carriers.filter (fun p => M ∣ A.height p)
  let region (p : ArrayCarrier P) := extrudedRegion movie start (A.height p)
    (arrayFootprint movie (A.atom p) scale).finsetCells
  change FiniteRegionTiling P (I.biUnion region)
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (A.disjoint (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hn)
      ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  · intro p hp
    change FiniteRegionTiling P (extrudedRegion movie start (A.height p)
      (arrayFootprint movie (A.atom p) scale).finsetCells)
    rw [extrudedRegion_box]
    exact arrayPeriodicJoin_positive M movie (A.atom p) scale start (A.height p)
      (hM p.1.val p.1.property) (Finset.mem_filter.mp hp).2

theorem positive_zeroPhase_tail (A : ArrayBoundary P movie scale) (M : ℕ) (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hHeight : M ∣ height) :
    FiniteRegionTiling P ((A.select fun p => M ∣ A.height p).above start height) := by
  classical
  let I := A.carriers.filter (fun p => M ∣ A.height p)
  let region (p : ArrayCarrier P) := extrudedRegion movie (start + (A.height p : ℤ)) (height - A.height p)
    (arrayFootprint movie (A.atom p) scale).finsetCells
  change FiniteRegionTiling P (I.biUnion region)
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (A.disjoint (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hn)
      ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  · intro p hp
    change FiniteRegionTiling P (extrudedRegion movie (start + (A.height p : ℤ)) (height - A.height p)
      (arrayFootprint movie (A.atom p) scale).finsetCells)
    rw [extrudedRegion_box]
    exact arrayPeriodicJoin_positive M movie (A.atom p) scale (start + (A.height p : ℤ)) (height - A.height p)
      (hM p.1.val p.1.property) (Nat.dvd_sub hHeight (Finset.mem_filter.mp hp).2)


theorem select_fits (A : ArrayBoundary P movie scale) {base : Finset (Site 3)} {height : ℕ}
    (H : ArrayCarrier P → Prop) [DecidablePred H] (hA : A.Fits base height) :
    (A.select H).Fits base height := fun p hp => hA p (Finset.mem_filter.mp hp).1

theorem below_select_union (A : ArrayBoundary P movie scale) (H : ArrayCarrier P → Prop)
    [DecidablePred H] (start : ℤ) :
    A.below start = (A.select H).below start ∪ (A.select fun p => ¬H p).below start := by
  ext u
  simp only [ArrayBoundary.below, arrayInputPrefix, ArrayBoundary.above, arrayOutputTail,
    select, atom, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hu⟩
    by_cases hH : H p
    · exact Or.inl ⟨p, ⟨hp, hH⟩, hu⟩
    · exact Or.inr ⟨p, ⟨hp, hH⟩, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩) <;> exact ⟨p, hp.1, hu⟩

theorem above_select_union (A : ArrayBoundary P movie scale) (H : ArrayCarrier P → Prop)
    [DecidablePred H] (start : ℤ) (height : ℕ) :
    A.above start height =
      (A.select H).above start height ∪ (A.select fun p => ¬H p).above start height := by
  ext u
  simp only [ArrayBoundary.below, arrayInputPrefix, ArrayBoundary.above, arrayOutputTail,
    select, atom, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hu⟩
    by_cases hH : H p
    · exact Or.inl ⟨p, ⟨hp, hH⟩, hu⟩
    · exact Or.inr ⟨p, ⟨hp, hH⟩, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩) <;> exact ⟨p, hp.1, hu⟩

theorem below_select_disjoint (A : ArrayBoundary P movie scale) (H : ArrayCarrier P → Prop)
    [DecidablePred H] (start : ℤ) :
    Disjoint ((A.select H).below start) ((A.select fun p => ¬H p).below start) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hn : p ≠ q := fun he => hq'.2 (he ▸ hp'.2)
  exact Finset.disjoint_left.mp (A.disjoint hp'.1 hq'.1 hn)
    ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

theorem above_select_disjoint (A : ArrayBoundary P movie scale) (H : ArrayCarrier P → Prop)
    [DecidablePred H] (start : ℤ) (height : ℕ) :
    Disjoint ((A.select H).above start height) ((A.select fun p => ¬H p).above start height) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hn : p ≠ q := fun he => hq'.2 (he ▸ hp'.2)
  exact Finset.disjoint_left.mp (A.disjoint hp'.1 hq'.1 hn)
    ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

open ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}
variable {A B : ArrayBoundary P movie scale} {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}

/-- Fill the omitted phase-zero prefixes and tails on their original
array sites. All surviving array sites and the physical reserve stay fixed. -/
theorem prune_zeroPhase (stage : PositiveArrayStage base A B reserve start height) (M : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hHeight : M ∣ height) :
    PositiveArrayStage base (A.select fun p => ¬(M ∣ A.height p))
      (B.select fun p => ¬(M ∣ B.height p)) reserve start height := by
  let oldIn := A.below start
  let oldOut := B.above start height
  let inZero := (A.select fun p => M ∣ A.height p).below start
  let outZero := (B.select fun p => M ∣ B.height p).above start height
  let input := (A.select fun p => ¬(M ∣ A.height p)).below start
  let output := (B.select fun p => ¬(M ∣ B.height p)).above start height
  let arena := extrudedRegion movie start height base
  have hIn : oldIn = inZero ∪ input := A.below_select_union _ start
  have hOut : oldOut = outZero ∪ output := B.above_select_union _ start height
  have hInSub : input ⊆ oldIn := by rw [hIn]; exact Finset.subset_union_right
  have hOutSub : output ⊆ oldOut := by rw [hOut]; exact Finset.subset_union_right
  have hzInSub : inZero ⊆ oldIn := by rw [hIn]; exact Finset.subset_union_left
  have hzOutSub : outZero ⊆ oldOut := by rw [hOut]; exact Finset.subset_union_left
  have hTile : FiniteRegionTiling P (inZero ∪ outZero) :=
    (A.positive_zeroPhase_prefix M start hM).union (B.positive_zeroPhase_tail M start height hM hHeight)
      (stage.boundaryDisjoint.mono hzInSub hzOutSub)
  have hSub : inZero ∪ outZero ⊆ arena :=
    Finset.union_subset (hzInSub.trans (ArrayBoundary.below_subset stage.inputFits start))
      (hzOutSub.trans (ArrayBoundary.above_subset stage.outputFits start))
  have hRemoved : Disjoint (reserve ∪ (input ∪ output)) (inZero ∪ outZero) := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact stage.reserveDisjoint.mono_right (Finset.union_subset
        (hzInSub.trans Finset.subset_union_left) (hzOutSub.trans Finset.subset_union_right))
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
          Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      · exact (A.below_select_disjoint _ start).symm
      · exact stage.boundaryDisjoint.mono hInSub hzOutSub
      · exact stage.boundaryDisjoint.symm.mono hOutSub hzInSub
      · exact (B.above_select_disjoint _ start height).symm
  have hOld : reserve ∪ (oldIn ∪ oldOut) =
      (reserve ∪ (input ∪ output)) ∪ (inZero ∪ outZero) := by
    rw [hIn, hOut]
    ac_rfl
  have hf : FiniteRegionTiling P (arena \ ((reserve ∪ (input ∪ output)) ∪ (inZero ∪ outZero))) := by
    rw [← hOld]
    exact stage.positive
  have h := FiniteRegionTiling.restore_relative_region hSub (Finset.empty_subset _) hRemoved hf
    (by simpa using hTile)
  refine ⟨A.select_fits _ stage.inputFits, B.select_fits _ stage.outputFits, stage.reserveSubset,
    stage.boundaryDisjoint.mono hInSub hOutSub, stage.reserveDisjoint.mono_right (Finset.union_subset
      (hInSub.trans Finset.subset_union_left) (hOutSub.trans Finset.subset_union_right)), ?_⟩
  simpa using h

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

