import Theorems.RectangleTilingsForeignEitherSidePadding
import Theorems.RectangleTilingsForeignExactPadding

/-! Widen several transverse coordinates while keeping two periodic
coordinates fixed. Every added shell has an exact positive tiling. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.tile_nested_shells {P : Finset (Box 4)} {U V W : Finset (Site 4)}
    (hUV : U ⊆ V) (hVW : V ⊆ W)
    (h₁ : FiniteRegionTiling P (V \ U)) (h₂ : FiniteRegionTiling P (W \ V)) :
    FiniteRegionTiling P (W \ U) := by
  have hApart : Disjoint (V \ U) (W \ V) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hu).1
  have hCover : (V \ U) ∪ (W \ V) = W \ U := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hV, hU⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨hVW hV, hU⟩
      · obtain ⟨hW, hV⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨hW, fun hU => hV (hUV hU)⟩
    · intro hu
      obtain ⟨hW, hU⟩ := Finset.mem_sdiff.mp hu
      by_cases hV : u ∈ V
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hV, hU⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hW, hV⟩)
  exact hCover ▸ h₁.union h₂ hApart

theorem TwoAxisCondition.exists_foreign_paddedAxes_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (p q : Fin 4) (J : Finset (Fin 4)) (floor : ℕ),
      B.IsNestedIn A → (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      p ≠ q → p ∉ J → q ∉ J →
      (M : ℤ) ∣ B.upper p - B.lower p → (M : ℤ) ∣ B.upper q - B.lower q →
      (∀ j ∈ J, B.upper j - B.lower j < (floor : ℤ) →
        ((C + floor + (M : ℕ) : ℕ) : ℤ) ≤ A.upper j - B.upper j ∨
          ((C + floor + (M : ℕ) : ℕ) : ℤ) ≤ B.lower j - A.lower j) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (∀ j ∈ J, (floor : ℤ) ≤ E.upper j - E.lower j) ∧
        (∀ j ∉ J, E.lower j = B.lower j ∧ E.upper j = B.upper j) ∧
        (∀ j, B.lower j - E.lower j < ((C + floor + (M : ℕ) : ℕ) : ℤ) ∧
          E.upper j - B.upper j < ((C + floor + (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ j, (M : ℤ) ∣ B.lower j - E.lower j ∧ (M : ℤ) ∣ E.upper j - B.upper j) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, pad⟩ := hP.exists_exact_side_padding_four M hM
  refine ⟨C, ?_⟩
  intro A B p q J floor hB hWidth hpq hp hq hPeriodP hPeriodQ hGap
  let cap := C + floor + (M : ℕ)
  have hCap : (0 : ℤ) < (cap : ℤ) := Int.ofNat_lt.mpr (M.pos.trans_le (Nat.le_add_left _ _))
  let amount := roundUpMultiple (M : ℕ) ((C : ℤ) + (floor : ℤ))
  obtain ⟨hDiv, hAmount, hAmountUpper⟩ := roundUpMultiple_spec M.pos ((C : ℤ) + (floor : ℤ))
  change (M : ℤ) ∣ amount at hDiv
  change (C : ℤ) + (floor : ℤ) ≤ amount at hAmount
  change amount < (C : ℤ) + (floor : ℤ) + (M : ℤ) at hAmountUpper
  have hAmountLe : (C : ℤ) ≤ amount := (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans hAmount
  have hAmountCap : amount < (cap : ℤ) := by simpa only [cap, Nat.cast_add] using hAmountUpper
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨B, hB, fun j => ⟨le_rfl, (hB j).2.1, le_rfl⟩, by simp, by simp, ?_, by simp, ?_⟩
    · intro j
      rw [sub_self, sub_self]
      exact ⟨hCap, hCap⟩
    · rw [Finset.sdiff_self]
      exact FiniteRegionTiling.empty P
  | @insert j J hj ih =>
    have hpJ : p ∉ J := fun h => hp (Finset.mem_insert_of_mem h)
    have hqJ : q ∉ J := fun h => hq (Finset.mem_insert_of_mem h)
    obtain ⟨E, hEA, hBE, hW, hSame, hEcap, hEDiv, hTile⟩ :=
      ih hpJ hqJ (fun k hk => hGap k (Finset.mem_insert_of_mem hk))
    have hPE := hSame p hpJ
    have hQE := hSame q hqJ
    have hJ := hSame j hj
    have hpj : p ≠ j := fun h => hp (Finset.mem_insert.mpr (Or.inl h))
    have hqj : q ≠ j := fun h => hq (Finset.mem_insert.mpr (Or.inl h))
    by_cases hSmall : B.upper j - B.lower j < (floor : ℤ)
    · have hWidthE (k : Fin 4) (_ : k ≠ j) : (C : ℤ) ≤ E.upper k - E.lower k := by
        have hOld := hWidth k
        have two := hBE k
        omega
      have hPeriods : ∃ u v : Fin 4, u ≠ v ∧ u ≠ j ∧ v ≠ j ∧
          (M : ℤ) ∣ E.upper u - E.lower u ∧ (M : ℤ) ∣ E.upper v - E.lower v :=
        ⟨p, q, hpq, hpj, hqj, by rwa [hPE.1, hPE.2], by rwa [hQE.1, hQE.2]⟩
      have hRoom := hGap j (Finset.mem_insert_self _ _) hSmall
      rw [← hJ.1, ← hJ.2] at hRoom
      obtain ⟨F, hFA, hEF, hGrowth, hKeep, hOuter⟩ :=
        pad A E j amount hEA hWidthE hPeriods hAmountLe
          (hRoom.imp (hAmountCap.le.trans) (hAmountCap.le.trans))
      have hBF : B.IsNestedIn F := fun k =>
        ⟨(hEF k).1.trans (hBE k).1, (hBE k).2.1, (hBE k).2.2.trans (hEF k).2.2⟩
      refine ⟨F, hFA, hBF, ?_, ?_, ?_, ?_,
        FiniteRegionTiling.tile_nested_shells hBE.finsetCells_subset hEF.finsetCells_subset hTile hOuter⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with he | hk
        · subst k
          have hw := (hEA j).2.1
          rcases hGrowth with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;> omega
        · have hkj : k ≠ j := fun he => hj (he ▸ hk)
          obtain ⟨hl, hh⟩ := hKeep k hkj
          rw [hl, hh]
          exact hW k hk
      · intro k hk
        have hkj : k ≠ j := fun he => hk (Finset.mem_insert.mpr (Or.inl he))
        have hkJ : k ∉ J := fun hh => hk (Finset.mem_insert_of_mem hh)
        exact ⟨(hKeep k hkj).1.trans (hSame k hkJ).1, (hKeep k hkj).2.trans (hSame k hkJ).2⟩
      · intro k
        by_cases hkj : k = j
        · subst k
          rw [← hJ.1, ← hJ.2]
          rcases hGrowth with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;> rw [hl, hh]
          · exact ⟨hCap, hAmountCap⟩
          · exact ⟨hAmountCap, hCap⟩
        · simpa only [(hKeep k hkj).1, (hKeep k hkj).2] using hEcap k
      · intro k
        by_cases hkj : k = j
        · subst k
          rw [← hJ.1, ← hJ.2]
          rcases hGrowth with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;> rw [hl, hh]
          · exact ⟨dvd_zero _, hDiv⟩
          · exact ⟨hDiv, dvd_zero _⟩
        · simpa only [(hKeep k hkj).1, (hKeep k hkj).2] using hEDiv k
    · refine ⟨E, hEA, hBE, ?_, fun k hk => hSame k (fun h => hk (Finset.mem_insert_of_mem h)), hEcap, hEDiv, hTile⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with he | hk
      · subst k
        rw [hJ.1, hJ.2]
        exact le_of_not_gt hSmall
      · exact hW k hk

end ContinuousRectangleTilings
