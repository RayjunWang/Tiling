import Theorems.RectangleTilingsAbsorbForeignNormalGaps
import Theorems.RectangleTilingsWideForeignCarrier
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! Protect late foreign rims when the original normal-to-wall buffer is
fixed early. Original carriers remain literal subsets of the padded ones. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_wideForeignCarrier_with_normal_contacts_four_with_short_periods
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (movie own firstAxis secondAxis : Fin 4)
      (floor bound : ℕ) (margin : ℤ),
      movie ≠ own → firstAxis ≠ movie → firstAxis ≠ own →
      secondAxis ≠ movie → secondAxis ≠ own → secondAxis ≠ firstAxis → 0 ≤ margin →
      B.IsNestedIn A → (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (M : ℤ) ∣ B.upper movie - B.lower movie → (M : ℤ) ∣ B.upper own - B.lower own →
      B.upper firstAxis - B.lower firstAxis ≤ (bound : ℤ) →
      B.upper secondAxis - B.lower secondAxis ≤ (bound : ℤ) →
      (B.lower movie = A.lower movie ∧ B.upper movie = A.upper movie) →
      (B.lower own = A.lower own ∨ (C : ℤ) ≤ B.lower own - A.lower own) →
      (B.upper own = A.upper own ∨ (C : ℤ) ≤ A.upper own - B.upper own) →
      let budget := C + floor + (M : ℕ)
      (∀ j ≠ movie, ((max floor bound + 4 * budget : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
      (∀ j ≠ movie, j ≠ own →
        (B.lower j = A.lower j ∨ margin + 2 * (budget : ℤ) ≤ B.lower j - A.lower j) ∧
        (B.upper j = A.upper j ∨ margin + 2 * (budget : ℤ) ≤ A.upper j - B.upper j)) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (∀ j ≠ movie, (floor : ℤ) ≤ E.upper j - E.lower j) ∧
        E.lower movie = B.lower movie ∧ E.upper movie = B.upper movie ∧
        (∀ j, (E.lower j = A.lower j ∨ margin < E.lower j - A.lower j) ∧
          (E.upper j = A.upper j ∨ margin < A.upper j - E.upper j)) ∧
        (∀ j ≠ own, B.lower j - E.lower j < 2 * (budget : ℤ) ∧ E.upper j - B.upper j < 2 * (budget : ℤ)) ∧
        (∀ j, B.lower j - E.lower j < margin + 2 * (budget : ℤ) ∧
          E.upper j - B.upper j < margin + 2 * (budget : ℤ)) ∧
        ((M : ℤ) ∣ E.upper firstAxis - E.lower firstAxis) ∧
        ((M : ℤ) ∣ E.upper secondAxis - E.lower secondAxis) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C₁, seed⟩ := hP.exists_periodicCarrier_either_padding_floor_four M hM
  obtain ⟨C₂, absorb⟩ := hP.exists_absorbForeignNormalGaps_four M hM
  obtain ⟨C₃, widen⟩ := hP.exists_wide_foreignCarrier_four_with_helper_period M hM
  let C := max C₁ (max C₂ C₃)
  refine ⟨C, ?_⟩
  intro A B movie own firstAxis secondAxis floor bound margin hmo hfm hfo hsm hso hsf hMargin hB hWidth
    hm ho hFirst hSecond hSpan hLo hHi budget hAmbient hOther
  have h₁ : (C₁ : ℤ) ≤ C := Int.ofNat_le.mpr (le_max_left _ _)
  have h₂ : (C₂ : ℤ) ≤ C := Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : (C₃ : ℤ) ≤ C := Int.ofNat_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  have bud (D : ℕ) (hD : (D : ℤ) ≤ C) :
      ((D + floor + (M : ℕ) : ℕ) : ℤ) ≤ (budget : ℤ) := by
    change _ ≤ ((C + floor + (M : ℕ) : ℕ) : ℤ)
    push_cast
    omega
  have hp : (0 : ℤ) < budget := Int.ofNat_lt.mpr (M.pos.trans_le (Nat.le_add_left _ _))
  let guard := margin + (budget : ℤ)
  have hg : 0 < guard := by dsimp only [guard]; omega
  have room (F : HalfOpenLatticeBox 4) (j : Fin 4) (hj : j ≠ movie)
      (hSmall : F.upper j - F.lower j ≤ ((max floor bound : ℕ) : ℤ)) :
      (budget : ℤ) ≤ A.upper j - F.upper j ∨ (budget : ℤ) ≤ F.lower j - A.lower j := by
    have h := hAmbient j hj
    push_cast at h
    omega
  obtain ⟨U, hUA, hBU, hfU, _, hSameU, hGrowU, hTileU⟩ :=
    seed A B firstAxis floor hB (fun j _ => h₁.trans (hWidth j))
      ⟨movie, own, hmo, hfm.symm, hfo.symm, hm, ho⟩
      ((room B firstAxis hfm (hFirst.trans (Int.ofNat_le.mpr (le_max_right _ _)))).imp
        ((bud C₁ h₁).trans) ((bud C₁ h₁).trans))
  have hOwnU := hSameU own hfo.symm
  have hMovieU := hSameU movie hfm.symm
  have hmU : (M : ℤ) ∣ U.upper movie - U.lower movie := by rwa [hMovieU.1, hMovieU.2]
  have hUwidth (j : Fin 4) (_ : j ≠ own) : (C₂ : ℤ) ≤ U.upper j - U.lower j := by
    have h := h₂.trans (hWidth j)
    have hs := hBU j
    omega
  have hUL : U.lower own = A.lower own ∨ (C₂ : ℤ) ≤ U.lower own - A.lower own := by
    rw [hOwnU.1]
    exact hLo.imp id (h₂.trans)
  have hUH : U.upper own = A.upper own ∨ (C₂ : ℤ) ≤ A.upper own - U.upper own := by
    rw [hOwnU.2]
    exact hHi.imp id (h₂.trans)
  obtain ⟨V, hVA, hUV, hSameV, hVL, hVH, hGrowV, hTileV⟩ :=
    absorb A U own guard hg hUA hUwidth ⟨movie, firstAxis, hfm.symm, hmo, hfo, hmU, hfU⟩ hUL hUH
  have hBV : B.IsNestedIn V := fun j => ⟨(hUV j).1.trans (hBU j).1, (hBU j).2.1,
    (hBU j).2.2.trans (hUV j).2.2⟩
  have hMovieV := hSameV movie hmo
  have hFirstV := hSameV firstAxis hfo
  have hSecondV := hSameV secondAxis hso
  have hSecondU := hSameU secondAxis hsf
  have hmV : (M : ℤ) ∣ V.upper movie - V.lower movie := by rwa [hMovieV.1, hMovieV.2]
  have hfV : (M : ℤ) ∣ V.upper firstAxis - V.lower firstAxis := by rwa [hFirstV.1, hFirstV.2]
  have hVWidth (j : Fin 4) : (C₃ : ℤ) ≤ V.upper j - V.lower j := by
    have h := h₃.trans (hWidth j)
    have hs := hBV j
    omega
  have hVRoom (j : Fin 4) (hj : j ≠ movie)
      (hz : j = secondAxis ∨ V.upper j - V.lower j < (floor : ℤ)) :
      (budget : ℤ) ≤ A.upper j - V.upper j ∨ (budget : ℤ) ≤ V.lower j - A.lower j := by
    apply room V j hj
    rcases hz with hz | hz
    · subst j
      rw [hSecondV.1, hSecondV.2, hSecondU.1, hSecondU.2]
      exact hSecond.trans (Int.ofNat_le.mpr (le_max_right _ _))
    · exact hz.le.trans (Int.ofNat_le.mpr (le_max_left _ _))
  obtain ⟨E, hEA, hVE, hFat, hEL, hEH, hAxisL, hAxisU, hGrowE, hSP, hTileE⟩ :=
    widen A V movie firstAxis firstAxis secondAxis floor hfm.symm hsm hsf hsf
      hVA hVWidth hmV hfV (fun j hj hz => (hVRoom j hj hz).imp ((bud C₃ h₃).trans) ((bud C₃ h₃).trans))
  have hF (j : Fin 4) : V.lower j - E.lower j < (budget : ℤ) ∧ E.upper j - V.upper j < (budget : ℤ) :=
    ⟨(hGrowE j).1.trans_le (bud C₃ h₃), (hGrowE j).2.trans_le (bud C₃ h₃)⟩
  have hWall (j : Fin 4) : (V.lower j = A.lower j ∨ margin + (budget : ℤ) ≤ V.lower j - A.lower j) ∧
      (V.upper j = A.upper j ∨ margin + (budget : ℤ) ≤ A.upper j - V.upper j) := by
    by_cases hj : j = movie
    · subst j
      rw [hMovieV.1, hMovieV.2, hMovieU.1, hMovieU.2]
      exact ⟨Or.inl hSpan.1, Or.inl hSpan.2⟩
    by_cases he : j = own
    · subst j
      exact ⟨hVL, hVH⟩
    obtain ⟨hl, hh⟩ := hSameV j he
    obtain ⟨hleft, hright⟩ := hOther j hj he
    have hx := hGrowU j
    have hbu := hBU j
    have hua := hUA j
    have hb := bud C₁ h₁
    rw [hl, hh]
    exact ⟨hleft.imp (fun h => by omega) (fun h => by omega),
      hright.imp (fun h => by omega) (fun h => by omega)⟩
  have hContacts := HalfOpenLatticeBox.expanded_preserves_walls hMargin hVA hVE hEA hF hWall
  have hBE : B.IsNestedIn E := fun j => ⟨(hVE j).1.trans (hBV j).1, (hBV j).2.1,
    (hBV j).2.2.trans (hVE j).2.2⟩
  have hLateral (j : Fin 4) (hj : j ≠ own) :
      B.lower j - E.lower j < 2 * (budget : ℤ) ∧ E.upper j - B.upper j < 2 * (budget : ℤ) := by
    have hs := hSameV j hj
    have hu := hGrowU j
    have he := hF j
    have hb := bud C₁ h₁
    omega
  have hTotal (j : Fin 4) :
      B.lower j - E.lower j < margin + 2 * (budget : ℤ) ∧
        E.upper j - B.upper j < margin + 2 * (budget : ℤ) := by
    by_cases hj : j = own
    · subst j
      have he := hF own
      dsimp only [guard] at hGrowV
      omega
    · have hh := hLateral j hj
      omega
  have hTileBV := FiniteRegionTiling.tile_nested_shells hBU.finsetCells_subset hUV.finsetCells_subset hTileU hTileV
  have hFP : (M : ℤ) ∣ E.upper firstAxis - E.lower firstAxis := by
    have h := dvd_add (dvd_add hAxisU hfV) hAxisL
    convert h using 1
    ring
  exact ⟨E, hEA, hBE, hFat, (hEL.trans hMovieV.1).trans hMovieU.1, (hEH.trans hMovieV.2).trans hMovieU.2,
    fun j => (hContacts j).2, hLateral, hTotal, hFP, hSP,
    FiniteRegionTiling.tile_nested_shells hBV.finsetCells_subset hVE.finsetCells_subset hTileBV hTileE⟩

theorem TwoAxisCondition.exists_wideForeignCarrier_with_normal_contacts_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (A B : HalfOpenLatticeBox 4) (movie own firstAxis secondAxis : Fin 4)
      (floor bound : ℕ) (margin : ℤ),
      movie ≠ own → firstAxis ≠ movie → firstAxis ≠ own →
      secondAxis ≠ movie → secondAxis ≠ own → secondAxis ≠ firstAxis → 0 ≤ margin →
      B.IsNestedIn A → (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (M : ℤ) ∣ B.upper movie - B.lower movie → (M : ℤ) ∣ B.upper own - B.lower own →
      B.upper firstAxis - B.lower firstAxis ≤ (bound : ℤ) →
      B.upper secondAxis - B.lower secondAxis ≤ (bound : ℤ) →
      (B.lower movie = A.lower movie ∧ B.upper movie = A.upper movie) →
      (B.lower own = A.lower own ∨ (C : ℤ) ≤ B.lower own - A.lower own) →
      (B.upper own = A.upper own ∨ (C : ℤ) ≤ A.upper own - B.upper own) →
      let budget := C + floor + (M : ℕ)
      (∀ j ≠ movie, ((max floor bound + 4 * budget : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
      (∀ j ≠ movie, j ≠ own →
        (B.lower j = A.lower j ∨ margin + 2 * (budget : ℤ) ≤ B.lower j - A.lower j) ∧
        (B.upper j = A.upper j ∨ margin + 2 * (budget : ℤ) ≤ A.upper j - B.upper j)) →
      ∃ E : HalfOpenLatticeBox 4, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        (∀ j ≠ movie, (floor : ℤ) ≤ E.upper j - E.lower j) ∧
        E.lower movie = B.lower movie ∧ E.upper movie = B.upper movie ∧
        (∀ j, (E.lower j = A.lower j ∨ margin < E.lower j - A.lower j) ∧
          (E.upper j = A.upper j ∨ margin < A.upper j - E.upper j)) ∧
        (∀ j ≠ own, B.lower j - E.lower j < 2 * (budget : ℤ) ∧ E.upper j - B.upper j < 2 * (budget : ℤ)) ∧
        (∀ j, B.lower j - E.lower j < margin + 2 * (budget : ℤ) ∧
          E.upper j - B.upper j < margin + 2 * (budget : ℤ)) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, pad⟩ := hP.exists_wideForeignCarrier_with_normal_contacts_four_with_short_periods M hM
  refine ⟨C, ?_⟩
  intro A B movie own firstAxis secondAxis floor bound margin hmo hfm hfo hsm hso hsf hMargin
    hB hWidth hm ho hFirst hSecond hSpan hLo hHi budget hAmbient hOther
  obtain ⟨E, hEA, hBE, hFat, hL, hU, hWall, hSide, hGrow, _, _, hTile⟩ :=
    pad A B movie own firstAxis secondAxis floor bound margin hmo hfm hfo hsm hso hsf hMargin
      hB hWidth hm ho hFirst hSecond hSpan hLo hHi hAmbient hOther
  exact ⟨E, hEA, hBE, hFat, hL, hU, hWall, hSide, hGrow, hTile⟩

end ContinuousRectangleTilings
