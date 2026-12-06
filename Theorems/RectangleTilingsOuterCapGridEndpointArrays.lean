import Theorems.RectangleTilingsOuterCapEndpointArrays

/-! Place a cap's actual arrays inside a reserved endpoint grid cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- Even when old holes cross the reserved cell, their bounded thin
directions give an actual clear packing room within that cell. The
resulting array anchors satisfy the cell's clearance and every original
hole's clearance simultaneously. -/
theorem exists_uniform_outerCapArrays_in_endpoint_cell (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type*} (B : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ N → (∀ p ∈ I, (H p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells)) →
      let V := B.finsetCells \ I.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P movie) V = 0 →
      ∀ (scale bound gap height : ℕ) (Q : HalfOpenLatticeBox 3), Nat.ModEq (M : ℕ) scale 1 →
      Q.IsNestedIn B →
      (∀ p ∈ I, ∃ j, (H p).upper j - (H p).lower j ≤ (bound : ℤ)) →
      (∀ j, ((((N + 1) * (footprintPackingWidth (M : ℕ) scale gap K + bound) : ℕ)) : ℤ) ≤
        Q.upper j - Q.lower j) →
      ∃ k ≤ K, ∃ a : Fin k → Atom P,
        let T := Finset.univ.biUnion (fun j => (arrayFootprint movie (a j) scale).finsetCells)
        (∀ j, (a j).height = height) ∧
        (∀ j t, Q.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
          (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ Q.upper t) ∧
        (∀ j t, B.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
          (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ B.upper t) ∧
        Pairwise (fun j k => (arrayFootprint movie (a j) scale).SeparatedBy
          (arrayFootprint movie (a k) scale) (gap : ℤ)) ∧
        (∀ j p, p ∈ I → (arrayFootprint movie (a j) scale).SeparatedBy (H p) (gap : ℤ)) ∧
        T ⊆ Q.finsetCells ∧ T ⊆ V ∧ FiniteRegionTiling (deleteAxisPalette P movie) T ∧
        finiteRegionCharge (periodPalette M) T = finiteRegionCharge (periodPalette M) V ∧
        finiteRegionCharge (periodPalette M) (V \ T) = 0 := by
  obtain ⟨K, chooseArrays⟩ := exists_uniform_outerCapArrays_in_clear_room M movie hM N
  refine ⟨K, ?_⟩
  intro ι B I H hCount hNested hDisj V hZero scale bound gap height Q hPhase hQ hSmall hWide
  let side := footprintPackingWidth (M : ℕ) scale gap K
  have hWide' (j : Fin 3) :
      ((((I.card + 1) * (side + bound + 2 * 0) + 2 * 0 : ℕ)) : ℤ) ≤ Q.upper j - Q.lower j := by
    simp only [mul_zero, Nat.add_zero]
    exact (Int.ofNat_le.mpr (Nat.mul_le_mul_right (side + bound) (Nat.succ_le_succ hCount))).trans (hWide j)
  obtain ⟨O, hSide, hMargin, hApart⟩ := exists_clearRoom_of_bounded_side Q I H bound side 0 0 hSmall hWide'
  have hOQ : O.IsNestedIn Q := by
    intro j
    have hm := hMargin j
    have hs := hSide j
    have hn := Int.natCast_nonneg side
    exact ⟨by omega, by omega, by omega⟩
  have hOB : O.IsNestedIn B := fun j =>
    ⟨(hQ j).1.trans (hOQ j).1, (hOQ j).2.1, (hOQ j).2.2.trans (hQ j).2.2⟩
  obtain ⟨k, hk, a, hHeight, hClear, hBClear, hSep, hAvoid, hIn, hV, hTile, hCharge, hResidual⟩ :=
    chooseArrays B I H hCount hNested hDisj hZero scale gap height O hPhase
      (fun j => (hSide j).ge) hOB hApart
  exact ⟨k, hk, a, hHeight, fun j => arrayFootprint_margin_mono (a j) hOQ (hClear j),
    hBClear, hSep, hAvoid, hIn.trans hOQ.finsetCells_subset, hV, hTile, hCharge, hResidual⟩

namespace ArrayBoundary

/-- Exact indexed room placements give a real boundary and its output
slots. This preserves every carrier, atom and literal prism, rather than
only its charge or residue. -/
theorem exists_outputBoundary_of_room {movie : Fin 4} {scale k : ℕ}
    (M : ℕ+) (a : Fin k → Atom P) (hScale : 0 < scale) (height : ℕ)
    (B O : HalfOpenLatticeBox 3) (width gap : ℕ)
    (hHeight : ∀ j, (a j).height = height)
    (hMargin : ∀ p j, O.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ O.upper j)
    (hApart : Pairwise fun j t => (arrayFootprint movie (a j) scale).SeparatedBy
      (arrayFootprint movie (a t) scale) (gap : ℤ))
    (hRow : O.IsNestedIn (arrayGridStrip B 0 width (height % (M : ℕ) + 1)))
    (hCol : O.IsNestedIn (arrayGridStrip B 1 width 0)) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = k ∧
      (∀ j, (a j).carrier ∈ A.carriers ∧ A.atom (a j).carrier = a j) ∧
      (∀ start, A.below start = arrayInputPrefix Finset.univ movie scale start a) ∧
      (∀ start H, A.above start H = arrayOutputTail Finset.univ movie scale start H a) ∧
      (∀ p ∈ A.carriers, A.height p = height) ∧ A.OutputRoomSlots M B width gap := by
  classical
  have hDisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun p => (arrayFootprint movie (a p) scale).finsetCells) :=
    fun _ _ _ _ hn => (hApart hn).disjoint_finsetCells (Int.natCast_nonneg gap)
  obtain ⟨A, hCount, hAtoms, hBelow, hAbove, hRead⟩ := exists_of_placed Finset.univ a hScale hDisj
  have hAHeight (p : ArrayCarrier P) (hp : p ∈ A.carriers) : A.height p = height := by
    obtain ⟨j, _, hj⟩ := hRead p hp
    exact (congrArg Atom.height hj).trans (hHeight j)
  refine ⟨A, by simpa only [Finset.card_univ, Fintype.card_fin] using hCount,
    fun j => hAtoms j (Finset.mem_univ _), hBelow, hAbove, hAHeight, ?_⟩
  apply outputRoomSlots_of_room M A B O width gap (height % (M : ℕ))
    (fun p hp => congrArg (fun h => h % (M : ℕ)) (hAHeight p hp)) hRow hCol
  intro p hp
  obtain ⟨j, _, hj⟩ := hRead p hp
  simpa only [hj] using hMargin j

end ArrayBoundary

end ContinuousRectangleTilings.ProjectedArray
