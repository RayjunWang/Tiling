import Theorems.RectangleTilingsOuterCapEndpointArrays
import Theorems.RectangleTilingsStoredArrayRoomRestore

/-! Select actual cap arrays together with their positively tiled holding
room.  The internal holding gap is chosen before the literal room and
does not depend on any later exterior chart mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem TwoAxisCondition.exists_uniform_outerCapArrays_withHoldingRoom
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ N : ℕ, ∃ K : ℕ, ∀ requestedGap : ℕ,
      ∃ gap room : ℕ, requestedGap ≤ gap ∧
      ∀ {ι : Type*} (B : HalfOpenLatticeBox 3) (I : Finset ι)
        (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ N → (∀ p ∈ I, (H p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells)) →
      let V := B.finsetCells \ I.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P movie) V = 0 →
      ∀ (height : ℕ) (O : HalfOpenLatticeBox 3), Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (room : ℤ) ≤ O.upper j - O.lower j) →
      (∀ j, (M : ℤ) ∣ O.upper j - O.lower j) → O.finsetCells ⊆ V →
      ∃ k ≤ K, ∃ a : Fin k → Atom P,
        let T := Finset.univ.biUnion (fun j => (arrayFootprint movie (a j) scale).finsetCells)
        (∀ j, (a j).height = height) ∧
        (∀ j t, O.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
          (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ O.upper t) ∧
        Pairwise (fun j k => (arrayFootprint movie (a j) scale).SeparatedBy
          (arrayFootprint movie (a k) scale) (gap : ℤ)) ∧
        T ⊆ O.finsetCells ∧ T ⊆ V ∧ FiniteRegionTiling (deleteAxisPalette P movie) T ∧
        finiteRegionCharge (periodPalette M) T = finiteRegionCharge (periodPalette M) V ∧
        finiteRegionCharge (periodPalette M) (V \ T) = 0 ∧
        FiniteRegionTiling (deleteAxisPalette P movie) (O.finsetCells \ T) := by
  obtain ⟨D, hD, stored⟩ := hP.exists_positiveStoredArrayRoom_three movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, stored⟩ := stored M hM hDM
  refine ⟨minimum, hMinimum, fun scale hScale N => ?_⟩
  obtain ⟨K, chooseArrays⟩ := exists_uniform_outerCapArrays_in_room M movie hM N
  obtain ⟨holdingGap, holdingRoom, restore⟩ := stored scale hScale K
  refine ⟨K, fun requestedGap => ?_⟩
  let gap := max requestedGap holdingGap
  let room := max holdingRoom (footprintPackingWidth (M : ℕ) scale gap K)
  refine ⟨gap, room, le_max_left _ _, ?_⟩
  intro ι B I H hCount hNest hDisj V hZero height O hPhase hWidth hPeriod hO
  have hPacking (j : Fin 3) :
      (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans (hWidth j)
  obtain ⟨k, hk, a, hHeight, hMargin, hApart, hInside, hAvailable, hTile, hCharge, hRest⟩ :=
    chooseArrays B I H hCount hNest hDisj hZero scale gap height O hPhase hPacking hO
  refine ⟨k, hk, a, hHeight, hMargin, hApart, hInside, hAvailable, hTile, hCharge, hRest, ?_⟩
  have hScalePos : 0 < scale := hMinimum.trans_le hScale
  have hApartCells : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun j => (arrayFootprint movie (a j) scale).finsetCells) := by
    intro j _ l _ hne
    exact (hApart hne).disjoint_finsetCells (Int.natCast_nonneg _)
  obtain ⟨A, hCard, hAtom, _, _, hRead⟩ :=
    ArrayBoundary.exists_of_placed Finset.univ a hScalePos hApartCells
  have hSupport : A.footprintSupport =
      Finset.univ.biUnion (fun j => (arrayFootprint movie (a j) scale).finsetCells) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j, _, he⟩ := hRead p hp
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa only [he] using hx⟩
    · intro hx
      obtain ⟨j, _, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hp, he⟩ := hAtom j (Finset.mem_univ _)
      exact Finset.mem_biUnion.mpr ⟨((a j).tile, (a j).anchor), hp, by simpa only [he] using hx⟩
  rw [← hSupport]
  apply restore O A
  · intro j
    exact (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWidth j)
  · exact hPeriod
  · have hc : A.carriers.card = k := by simpa only [Finset.card_univ, Fintype.card_fin] using hCard
    exact hc.trans_le hk
  · intro p hp j
    obtain ⟨u, _, he⟩ := hRead p hp
    rw [he]
    have hm := hMargin u j
    have hg : (holdingGap : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_right _ _)
    exact ⟨by omega, by omega⟩
  · intro p hp q hq hpq
    obtain ⟨u, _, hu⟩ := hRead p hp
    obtain ⟨v, _, hv⟩ := hRead q hq
    have huv : u ≠ v := by
      intro he
      subst v
      exact hpq (Prod.ext (congrArg Atom.tile (hu.trans hv.symm))
        (congrArg Atom.anchor (hu.trans hv.symm)))
    rw [hu, hv]
    exact (hApart huv).lower_gap (Int.ofNat_le.mpr (le_max_right _ _))

end ContinuousRectangleTilings.ProjectedArray
