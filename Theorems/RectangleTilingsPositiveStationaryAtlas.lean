import Theorems.RectangleTilingsRetainedEnclosureAtlas
import Theorems.RectangleTilingsCommonAtlasCuts
import Theorems.RectangleTilingsOrdinaryStationaryEnclosures
import Theorems.RectangleTilingsNativePhysicalHoleClearance
import Theorems.RectangleTilingsOwnedChartHoleFamilies

/-! Fill the exact complement of protected lanes and literal bounded holes. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

/-- Choose the cut thickness after the finite registry size while retaining
the early minimum for each bounded physical hole. The long reservations
can use wall-phase cuts; bounded originals are restored as holes in whole
owner cells, so a distant rod's coordinate cuts never cut an old hole. -/
theorem TwoAxisCondition.exists_positiveStationaryAtlas_three_periodBound
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
      ∀ longCount oldCount oldBound : ℕ,
      ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (E : V → HalfOpenLatticeBox 3)
        (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (phase : Site 3) (mesh : ℕ),
      let omitted := Finset.univ.biUnion fun p => (E p).finsetCells
      let physical := I.biUnion fun p => (old p).finsetCells
      Fintype.card V ≤ longCount → I.card ≤ oldCount →
      max fat clearance ≤ mesh →
      (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
      StationaryAtlasCuts B phase mesh fat E →
      (∀ p, (E p).IsNestedIn B) → (∀ p j, (E p).lower j < (E p).upper j) →
      (∀ p, NonspanningTwo B (E p)) → (Pairwise fun p q => (E p).SeparatedBy (E q) 1) →
      (∀ p ∈ I, (old p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
        ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
      (∀ p ∈ I, ∀ q, (old p).SeparatedBy (E q) (4 * (mesh : ℤ) + 1)) →
      finiteRegionCharge Q (B.finsetCells \ (omitted ∪ physical)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (omitted ∪ physical)) := by
  obtain ⟨D, hD, setup⟩ := hQ.exists_positiveOwnedChartHoleFamilies_three_periodBound
  refine ⟨D, hD, fun M hM hMD => ?_⟩
  obtain ⟨minimum, hMinimum, hMinimumPeriod, setup⟩ := setup M hM hMD
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun longCount oldCount oldBound => ?_⟩
  let n := 2 * (longCount + oldCount) + 2
  let N := (n * n) ^ 3 + oldCount
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := setup N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro V ι _ B E I old phase mesh omitted physical hLongCount hCount hMesh hLarge hCuts
    hENest hEPos hESpan hEPair hOldNest hOldSize hOldWall hOldPair hOldClear hZero
  letI : DecidableEq (V ⊕ ι) := Classical.decEq _
  have hFatMesh : fat ≤ mesh := (le_max_left _ _).trans hMesh
  have hClearMesh : clearance ≤ mesh := (le_max_right _ _).trans hMesh
  have hMeshPos := hFat.trans_le hFatMesh
  obtain ⟨atlas, hAtlas⟩ := hCuts
  let J := (Finset.univ : Finset V).disjSum I
  let K := (∅ : Finset V).disjSum I
  have hK : K ⊆ J := by
    rintro (p | p) hp
    · exact (Finset.notMem_empty p (Finset.inl_mem_disjSum.mp hp)).elim
    · exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hp)
  let raw (p : ↥I) := old p.val
  have hRawPos (p : ↥I) (j : Fin 3) : (raw p).lower j < (raw p).upper j := by
    have h := (hOldSize p.val p.property j).1
    have hm := Int.natCast_pos.mpr hMinimum
    exact lt_of_sub_pos (hm.trans_le h)
  have build (p : ↥I) := exists_phaseEnclosure_with_near_walls B (raw p) phase mesh fat hMeshPos hFatMesh
    (hOldNest p.val p.property) (hRawPos p)
  choose room hRoom using build
  let chosen (p : ι) := if hp : p ∈ I then room ⟨p, hp⟩ else B
  have hChosen (p : ι) (hp : p ∈ I) : chosen p = room ⟨p, hp⟩ := dif_pos hp
  let box : V ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim E chosen
  have hBPos (j : Fin 3) : B.lower j < B.upper j := by
    have h := hLarge j
    have h₁ := Int.natCast_nonneg oldBound
    have h₂ := Int.natCast_nonneg mesh
    omega
  have hRooms (p : ι) (hp : p ∈ I) := hRoom ⟨p, hp⟩
  have hStep (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (old p).lower j - (chosen p).lower j ≤ 4 * (mesh : ℤ) ∧
      (chosen p).upper j - (old p).upper j ≤ 4 * (mesh : ℤ) := by
    rw [hChosen p hp]
    exact (hRooms p hp).2.2.2.1 j
  have hAllowed (p : V ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      atlas.allowed j ((box p).lower j) ∧ atlas.allowed j ((box p).upper j) := by
    cases p with
    | inl p => exact hAtlas p j
    | inr p =>
      have hm := Finset.inr_mem_disjSum.mp hp
      change atlas.allowed j ((chosen p).lower j) ∧ atlas.allowed j ((chosen p).upper j)
      rw [hChosen p hm]
      exact ⟨atlas.regular j _ ((hRooms p hm).2.2.1 j).1,
        atlas.regular j _ ((hRooms p hm).2.2.1 j).2⟩
  have hJNest (p : V ⊕ ι) (hp : p ∈ J) : (box p).IsNestedIn B := by
    cases p with
    | inl p => exact hENest p
    | inr p =>
      have hm := Finset.inr_mem_disjSum.mp hp
      change (chosen p).IsNestedIn B
      rw [hChosen p hm]
      exact (hRooms p hm).2.1
  have hJPos (p : V ⊕ ι) (hp : p ∈ J) (j : Fin 3) : (box p).lower j < (box p).upper j := by
    cases p with
    | inl p => exact hEPos p j
    | inr p =>
      have hm := Finset.inr_mem_disjSum.mp hp
      change (chosen p).lower j < (chosen p).upper j
      rw [hChosen p hm]
      have h := (hRooms p hm).1 j
      exact h.1.trans_lt ((hRawPos ⟨p, hm⟩ j).trans_le h.2.2)
  have hJSpan (p : V ⊕ ι) (hp : p ∈ J) : NonspanningTwo B (box p) := by
    cases p with
    | inl p => exact hESpan p
    | inr p =>
      have hm := Finset.inr_mem_disjSum.mp hp
      have hFree (j : Fin 3) : B.lower j < (chosen p).lower j ∨ (chosen p).upper j < B.upper j := by
        have h := (hOldSize p hm j).2
        have h₁ := hStep p hm j
        have h₂ := hLarge j
        omega
      exact ⟨0, 1, by decide, hFree 0, hFree 1⟩
  have hAway (p : ι) (hp : p ∈ I) (q : V) : (chosen p).SeparatedBy (E q) 1 := by
    obtain ⟨j, hj | hj⟩ := hOldClear p hp q
    all_goals
      have h := hStep p hp j
      exact ⟨j, by first | exact Or.inl (by omega) | exact Or.inr (by omega)⟩
  have hJPair : (J : Set (V ⊕ ι)).Pairwise fun p q => (box p).SeparatedBy (box q) 1 := by
    rintro (p | p) hp (q | q) hq hn
    · exact hEPair (fun h => hn (congrArg Sum.inl h))
    · obtain ⟨j, hj⟩ := hAway q (Finset.inr_mem_disjSum.mp hq) p
      exact ⟨j, hj.symm⟩
    · exact hAway p (Finset.inr_mem_disjSum.mp hp) q
    · have hp' := Finset.inr_mem_disjSum.mp hp
      have hq' := Finset.inr_mem_disjSum.mp hq
      change (chosen p).SeparatedBy (chosen q) 1
      obtain ⟨j, hj | hj⟩ := hOldPair hp' hq' (fun h => hn (congrArg Sum.inr h))
      all_goals
        have h₁ := hStep p hp' j
        have h₂ := hStep q hq' j
        exact ⟨j, by first | exact Or.inl (by omega) | exact Or.inr (by omega)⟩
  obtain ⟨A, hA, hFind⟩ := exists_retainedEnclosureAtlas B J K box fat hK hBPos
    (atlas.endpoint_gaps J box hAllowed) hJNest hJPos hJSpan hJPair
  have hN : A.count ≤ N := by
    have hJC : J.card ≤ longCount + oldCount := by
      simp only [J, Finset.card_disjSum, Finset.card_univ]
      exact Nat.add_le_add hLongCount hCount
    have hKC : K.card ≤ oldCount := by simpa [K] using hCount
    exact hA.trans (by dsimp [N, n]; gcongr)
  have hOwned (p : ↥I) : ∃ v, A.cell v = chosen p.val :=
    hFind (.inr p.val) (Finset.inr_mem_disjSum.mpr p.property)
  choose owner hOwner using hOwned
  let ownerAll (p : ι) := if hp : p ∈ I then owner ⟨p, hp⟩ else A.root
  have hCell (p : ι) (hp : p ∈ I) : A.cell (ownerAll p) = room ⟨p, hp⟩ := by
    rw [show ownerAll p = owner ⟨p, hp⟩ from dif_pos hp, hOwner, hChosen p hp]
  have hOldIn (p : ι) (hp : p ∈ I) : (old p).IsNestedIn (A.cell (ownerAll p)) := by
    rw [hCell p hp]
    exact (hRooms p hp).1
  have hLegal (p : ι) (hp : p ∈ I) : A.HoleClear clearance (ownerAll p) (old p) := by
    apply A.holeClear_of_ambient_margins (Int.natCast_pos.mpr hFat) B Finset.sdiff_subset
    · intro j
      rw [hCell p hp]
      have h := (hRooms p hp).2.2.2.2.1 j
      change (if (old p).lower j - B.lower j < 4 * (mesh : ℤ) then (room ⟨p, hp⟩).lower j = B.lower j
        else (mesh : ℤ) ≤ (old p).lower j - (room ⟨p, hp⟩).lower j ∧ _) at h
      split_ifs at h
      · rcases (hOldWall p hp j).1 with hw | hg
        · exact Or.inl ⟨hw.trans h.symm, h⟩
        · exact Or.inr (by rwa [h])
      · exact Or.inr ((Int.ofNat_le.mpr hClearMesh).trans h.1)
    · intro j
      rw [hCell p hp]
      have h := (hRooms p hp).2.2.2.2.2 j
      change (if B.upper j - (old p).upper j < 4 * (mesh : ℤ) then (room ⟨p, hp⟩).upper j = B.upper j
        else (mesh : ℤ) ≤ (room ⟨p, hp⟩).upper j - (old p).upper j ∧ _) at h
      split_ifs at h
      · rcases (hOldWall p hp j).2 with hw | hg
        · exact Or.inl ⟨hw.trans h.symm, h⟩
        · exact Or.inr (by rwa [h])
      · exact Or.inr ((Int.ofNat_le.mpr hClearMesh).trans h.1)
  have hResidual : cohortCommonExterior B (J \ K) box \ physical = B.finsetCells \ (omitted ∪ physical) := by
    have hOmit : (J \ K).biUnion (fun p => (box p).finsetCells) = omitted := by
      ext u
      constructor
      · rintro hu
        obtain ⟨p | p, hp, hx⟩ := Finset.mem_biUnion.mp hu
        · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩
        · exact ((Finset.mem_sdiff.mp hp).2
            (Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp (Finset.mem_sdiff.mp hp).1))).elim
      · rintro hu
        obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨Sum.inl p, Finset.mem_sdiff.mpr
          ⟨Finset.inl_mem_disjSum.mpr (Finset.mem_univ _),
            fun hp => Finset.notMem_empty p (Finset.inl_mem_disjSum.mp hp)⟩, hx⟩
    rw [cohortCommonExterior, hOmit]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsep : (I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (clearance : ℤ) := by
    intro p hp q hq hn
    apply (hOldPair hp hq hn).lower_gap
    have h := Int.ofNat_le.mpr hClearMesh
    have hm := Int.natCast_nonneg mesh
    omega
  have hFill := fill A I old ownerAll hN hCount hOldIn hOldSize hLegal hsep (hResidual.symm ▸ hZero)
  exact hResidual ▸ hFill

theorem TwoAxisCondition.exists_positiveStationaryAtlas_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ longCount oldCount oldBound : ℕ,
      ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (E : V → HalfOpenLatticeBox 3)
        (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (phase : Site 3) (mesh : ℕ),
      let omitted := Finset.univ.biUnion fun p => (E p).finsetCells
      let physical := I.biUnion fun p => (old p).finsetCells
      Fintype.card V ≤ longCount → I.card ≤ oldCount →
      max fat clearance ≤ mesh →
      (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
      StationaryAtlasCuts B phase mesh fat E →
      (∀ p, (E p).IsNestedIn B) → (∀ p j, (E p).lower j < (E p).upper j) →
      (∀ p, NonspanningTwo B (E p)) → (Pairwise fun p q => (E p).SeparatedBy (E q) 1) →
      (∀ p ∈ I, (old p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
        ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
      (∀ p ∈ I, ∀ q, (old p).SeparatedBy (E q) (4 * (mesh : ℤ) + 1)) →
      finiteRegionCharge Q (B.finsetCells \ (omitted ∪ physical)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (omitted ∪ physical)) :=
  (hQ.exists_positiveStationaryAtlas_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings
