import Theorems.RectangleTilingsArrayTrackRooms

/-! Preserve the exact waiting arrays during a parallel neutral stage. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

@[simp] theorem ArrayBoundary.upwardBy_zero (A : ArrayBoundary P movie scale) :
    A.upwardBy (fun _ => 0) = A := by
  cases A
  simp [ArrayBoundary.upwardBy]

/-- A waiting room has the same indexed arrays on both interfaces. The
room's side lengths and movie height supply the period tiling of the
whole physical background around the placed footprints. -/
theorem TwoAxisCondition.exists_periodicWaitingArrayRoom_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ scale : ℕ, minimum ≤ scale →
    ∀ maxCount : ℕ, ∃ gap room : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ) (H : ℕ),
      I.card ≤ maxCount →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (M : ℕ) ∣ H →
      (∀ p ∈ I, (a p).height ≤ H) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      ∃ A : ArrayBoundary P movie scale,
        A.carriers.card = I.card ∧
        (∀ p ∈ I, ((a p).tile, (a p).anchor) ∈ A.carriers ∧ A.atom ((a p).tile, (a p).anchor) = a p) ∧
        (∀ p ∈ A.carriers, ∃ j ∈ I, A.atom p = a j) ∧
        PositiveArrayStage B.finsetCells A A ∅ start H := by
  obtain ⟨D, hD, make⟩ := exists_periodicRoom_arrayUpdates_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, make⟩ := make M hM hDM
  refine ⟨minimum, hMinimum, fun scale hs maxCount => ?_⟩
  obtain ⟨gap, room, make⟩ := make scale hs maxCount
  refine ⟨gap, room, ?_⟩
  intro ι I a B start H hCount hRoom hB hH hHeights hInside hSep
  have hDisj : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells) :=
    fun {_} hp {_} hq hne => (hSep hp hq hne).disjoint_finsetCells (Int.natCast_nonneg _)
  obtain ⟨A, hCard, hInput, _, _, hRead⟩ := ArrayBoundary.exists_of_placed I a (hMinimum.trans_le hs) hDisj
  refine ⟨A, hCard, hInput, hRead, ?_⟩
  have hGap (p : ArrayCarrier P) (hp : p ∈ A.carriers) (j : Fin 3) :
      B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
        (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j := by
    obtain ⟨q, hq, he⟩ := hRead p hp
    rw [he]
    exact hInside q hq j
  have hSpread : (A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ) := by
    intro p hp q hq hn
    obtain ⟨j, hj, h1⟩ := hRead p hp
    obtain ⟨k, hk, h2⟩ := hRead q hq
    have hjk : j ≠ k := by
      intro h
      subst k
      have he := h1.trans h2.symm
      exact hn (Prod.ext (congrArg Atom.tile he) (congrArg Atom.anchor he))
    change (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)
    rw [h1, h2]
    exact hSep hj hk hjk
  have hHeight (p : ArrayCarrier P) (hp : p ∈ A.carriers) : A.height p + 0 ≤ H := by
    obtain ⟨j, hj, he⟩ := hRead p hp
    simpa only [Nat.add_zero] using (congrArg Atom.height he).trans_le (hHeights j hj)
  have hs := make B A (fun _ => 0) start H hRoom hB (hCard.trans_le hCount) hGap hSpread hH hHeight
    (fun _ _ => dvd_zero _)
  simpa only [ArrayBoundary.upwardBy_zero] using hs

end ContinuousRectangleTilings.ProjectedArray

