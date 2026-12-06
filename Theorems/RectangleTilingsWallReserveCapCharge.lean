import Theorems.RectangleTilingsCompressedHeterogeneousCap
import Theorems.RectangleTilingsRestoredWallProtectedAuxiliaryCover

/-! Exact physical cap region and charge under the early wall reserves. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve

theorem shortenBox_pos {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (j : Fin d) (h : B.lower j < B.upper j) :
    (shortenBox A reserve B).lower j < (shortenBox A reserve B).upper j := by
  exact lt_of_not_ge (fun he => h.not_ge ((shorten_le_iff hReserve (hRoom j) (hB j).2 (hB j).1).mp he))

theorem shortenBox_width_of_surplus {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve need : ℤ}
    (hReserve : 0 ≤ reserve) (hNeed : 0 < need) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (j : Fin d) (h : need + 2 * reserve ≤ B.upper j - B.lower j) :
    need ≤ (shortenBox A reserve B).upper j - (shortenBox A reserve B).lower j :=
  shortenBox_width hRoom hReserve hB j (by omega) (by split_ifs <;> omega)

theorem shortenBox_separated {d : ℕ} {A B C : HalfOpenLatticeBox d} {reserve gap : ℤ}
    (hReserve : 0 ≤ reserve) (hGap : 0 < gap) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (hC : EligibleBox A C reserve) (h : B.SeparatedBy C (gap + 2 * reserve)) :
    (shortenBox A reserve B).SeparatedBy (shortenBox A reserve C) gap := by
  obtain ⟨j, h | h⟩ := h
  · refine ⟨j, Or.inl ?_⟩
    have he := shorten_width_of_boundarySurplus (hRoom j) hReserve (hB j).2 (hC j).1 (need := gap)
      (by omega) (by split_ifs <;> omega)
    change shorten (A.lower j) (A.upper j) reserve (B.upper j) + gap ≤
      shorten (A.lower j) (A.upper j) reserve (C.lower j)
    omega
  · refine ⟨j, Or.inr ?_⟩
    have he := shorten_width_of_boundarySurplus (hRoom j) hReserve (hC j).2 (hB j).1 (need := gap)
      (by omega) (by split_ifs <;> omega)
    change shorten (A.lower j) (A.upper j) reserve (C.upper j) + gap ≤
      shorten (A.lower j) (A.upper j) reserve (B.lower j)
    omega

theorem shortened_box_width_interior {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (j : Fin d)
    (hL : A.lower j + reserve < B.lower j ∧ B.lower j < A.upper j - reserve)
    (hU : A.lower j + reserve < B.upper j ∧ B.upper j < A.upper j - reserve) :
    (shortenBox A reserve B).upper j - (shortenBox A reserve B).lower j = B.upper j - B.lower j :=
  shortened_gap_interior hReserve hL hU

theorem eligibleBox_of_interiorCuts {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve : ℤ}
    (h : ∀ j, (A.lower j + reserve < B.lower j ∧ B.lower j < A.upper j - reserve) ∧
      (A.lower j + reserve < B.upper j ∧ B.upper j < A.upper j - reserve)) : EligibleBox A B reserve :=
  fun j => ⟨Or.inr (Or.inr (h j).1), Or.inr (Or.inr (h j).2)⟩

theorem shortenBoxes_exact_and_charge
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (period : ℕ+)
    (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    (A : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve) (hDvd : (period : ℤ) ∣ reserve)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    {κ τ : Type*} (I : Finset κ) (J : Finset τ)
    (B : κ → HalfOpenLatticeBox 3) (H : τ → HalfOpenLatticeBox 3)
    (hBCut : ∀ p ∈ I, EligibleBox A (B p) reserve) (hHCut : ∀ p ∈ J, EligibleBox A (H p) reserve)
    (hBOrd : ∀ p ∈ I, ∀ j, (B p).lower j ≤ (B p).upper j)
    (hHOrd : ∀ p ∈ J, ∀ j, (H p).lower j ≤ (H p).upper j)
    (hBPair : (I : Set κ).PairwiseDisjoint fun p => (B p).finsetCells)
    (hHPair : (J : Set τ).PairwiseDisjoint fun p => (H p).finsetCells)
    (hSub : (J.biUnion fun p => (H p).finsetCells) ⊆ I.biUnion fun p => (B p).finsetCells) :
    let U := (I.biUnion fun p => (B p).finsetCells) \ J.biUnion fun p => (H p).finsetCells
    let u := (I.biUnion fun p => (shortenBox A reserve (B p)).finsetCells) \
      J.biUnion fun p => (shortenBox A reserve (H p)).finsetCells
    stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve) u = U ∧
      finiteRegionCharge Q u = finiteRegionCharge Q U := by
  intro U u
  let φ (j : Fin 3) := restore (A.lower j) (A.upper j) reserve
  have hm (j : Fin 3) : StrictMono (φ j) := restore_strictMono hReserve
  have hS := stretch_shortenBoxes I B hReserve hRoom hBCut
  have hH := stretch_shortenBoxes J H hReserve hRoom hHCut
  have hSub' : (J.biUnion fun p => (shortenBox A reserve (H p)).finsetCells) ⊆
      I.biUnion fun p => (shortenBox A reserve (B p)).finsetCells := by
    apply (stretchRegion_subset_iff φ hm _ _).mp
    rw [hH, hS]
    exact hSub
  constructor
  · change stretchRegion φ (_ \ _) = _
    rw [stretchRegion_sdiff φ hm, hS, hH]
  · change finiteRegionCharge Q (_ \ _) = finiteRegionCharge Q (_ \ _)
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub', finiteRegionCharge_sdiff_of_subset _ _ _ hSub,
      finiteRegionCharge_shortenBoxes_eq hQ period hPeriod I B hReserve hDvd hRoom hBCut hBOrd hBPair,
      finiteRegionCharge_shortenBoxes_eq hQ period hPeriod J H hReserve hDvd hRoom hHCut hHOrd hHPair]

end ContinuousRectangleTilings.EarlyWallReserve
