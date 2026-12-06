import Theorems.RectangleTilingsPositiveExteriorFaceHoles

/-! Install several literal old fragments in each marked native chart cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each native receiver owns one full marked cell and a bounded finite
family of old boxes. Empty cells receive the genuinely empty inventory.
The installed global inventory has exactly the original physical union. -/
theorem ExteriorFatChart.install_markedHoleFamilies {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
    (mark : κ → Fin A.count) (hInj : Function.Injective mark)
    (nativeCount : κ → ℕ) (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3)
    (oldCount minimum oldBound clearance : ℕ)
    (hCount : ∀ i, nativeCount i ≤ oldCount)
    (hNest : ∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i)))
    (hWidth : ∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
      (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ))
    (hClear : ∀ i p, A.HoleClear clearance (mark i) (nativeHole i p))
    (hSep : ∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) :
    ∃ (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3),
      (∀ v, n v ≤ oldCount) ∧
      (∀ v p, (H v p).IsNestedIn (A.cell v)) ∧
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ v p, A.HoleClear clearance v (H v p)) ∧
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) ∧
      (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (H v p).finsetCells) =
        Finset.univ.biUnion (fun i => Finset.univ.biUnion fun p => (nativeHole i p).finsetCells) := by
  classical
  let family (i : κ) := Finset.univ.biUnion fun p => (nativeHole i p).finsetCells
  let regionAt (v : Fin A.count) := (Finset.univ.filter fun i => mark i = v).biUnion family
  have perCell (v : Fin A.count) : ∃ (n : ℕ) (H : Fin n → HalfOpenLatticeBox 3),
      n ≤ oldCount ∧ (Finset.univ.biUnion fun p => (H p).finsetCells) = regionAt v ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ p, A.HoleClear clearance v (H p)) ∧
      Pairwise (fun p q => (H p).SeparatedBy (H q) (clearance : ℤ)) := by
    by_cases h : ∃ i, mark i = v
    · obtain ⟨i, rfl⟩ := h
      have hs : (Finset.univ.filter fun k => mark k = mark i) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact hInj.eq_iff
      refine ⟨nativeCount i, nativeHole i, hCount i, ?_, hNest i, hWidth i, hClear i, hSep i⟩
      dsimp [regionAt]
      rw [hs, Finset.singleton_biUnion]
    · have hs : (Finset.univ.filter fun i => mark i = v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact h ⟨i, (Finset.mem_filter.mp hi).2⟩
      refine ⟨0, Fin.elim0, Nat.zero_le _, ?_, fun p => Fin.elim0 p,
        fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      dsimp [regionAt]
      rw [hs, Finset.biUnion_empty]
      simp
  choose n H hN hLiteral hNesting hThickness hClearance hSeparate using perCell
  refine ⟨n, H, hN, hNesting, hThickness, hClearance, hSeparate, ?_⟩
  ext x
  simp only [hLiteral, regionAt, family, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_filter, true_and]
  exact ⟨fun ⟨_, i, _, p, hx⟩ => ⟨i, p, hx⟩,
    fun ⟨i, p, hx⟩ => ⟨mark i, i, rfl, p, hx⟩⟩

/-- Positive central bulk around many bounded old fragments per native
receiver. The common protected face is represented by the checked
`HoleClear` predicate, so it may be an internal cap/finger interface. -/
theorem TwoAxisCondition.exists_positiveMarkedFaceHoleFamilies_three_periodBound
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
      ∀ N oldCount oldBound : ℕ, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
        (mark : κ → Fin A.count) (nativeCount : κ → ℕ)
        (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N → (∀ i, nativeCount i ≤ oldCount) →
      (∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i))) →
      (∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
        (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, A.HoleClear clearance (mark i) (nativeHole i p)) →
      (∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) := by
  obtain ⟨D, hD, hFill⟩ := hP.exists_positiveExteriorFatChart_faceHoles_three_periodBound
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, hMinimumPeriod, hFill⟩ := hFill M hM hDM
  refine ⟨minimum, hMin, hMinimumPeriod, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, hFill⟩ := hFill N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro region A κ inst mark nativeCount nativeHole hInj hN hCount hNest hWidth hHoleClear hSep hZero
  obtain ⟨n, H, hN', hNest', hWidth', hClear', hSep', hExact⟩ := A.install_markedHoleFamilies
    mark hInj nativeCount nativeHole oldCount minimum oldBound clearance hCount hNest hWidth hHoleClear hSep
  have hResult := hFill A n H hN hN' hNest' hWidth' hClear' hSep'
  dsimp only at hResult
  rw [hExact] at hResult
  exact hResult hZero

theorem TwoAxisCondition.exists_positiveMarkedFaceHoleFamilies_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ N oldCount oldBound : ℕ, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
        (mark : κ → Fin A.count) (nativeCount : κ → ℕ)
        (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N → (∀ i, nativeCount i ≤ oldCount) →
      (∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i))) →
      (∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
        (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, A.HoleClear clearance (mark i) (nativeHole i p)) →
      (∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) :=
  (hP.exists_positiveMarkedFaceHoleFamilies_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings
