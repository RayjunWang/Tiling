import Theorems.RectangleTilingsFullSpanBaseRunSplit

/-! Use the same period-correct split when bounded padding near two
opposite walls could otherwise make one continuing carrier span both. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.DirectionalHoleAdmissible

theorem exists_baseRun_split_with_normal_buffer
    {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4} (hn : normal ≠ movie)
    {M g0 bound gap buffer : ℕ}
    (hM : 0 < M) (hb : 0 < buffer)
    (H : DirectionalHoleAdmissible A B movie M g0 bound gap (.baseRun normal hn))
    (hSpace : 2 * (max g0 buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal) :
    ∃ cut : ℤ, let left := B.axisSlab normal (B.lower normal) cut
      let right := B.axisSlab normal cut (B.upper normal)
      cut ≡ B.lower normal [ZMOD (M : ℤ)] ∧
      (buffer : ℤ) ≤ B.upper normal - cut ∧ (buffer : ℤ) ≤ cut - B.lower normal ∧
      DirectionalHoleAdmissible A left movie M g0 bound gap (.baseRun normal hn) ∧
      DirectionalHoleAdmissible A right movie M g0 bound gap (.baseRun normal hn) ∧
      Disjoint left.finsetCells right.finsetCells ∧
      left.finsetCells ∪ right.finsetCells = B.finsetCells := by
  let D := A.axisSlab normal (B.lower normal) (B.upper normal)
  have hDN (i : Fin 4) (hi : i ≠ normal) : D.lower i = A.lower i ∧ D.upper i = A.upper i := by
    simp [D, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hi]
  have hD : D.lower normal = B.lower normal ∧ D.upper normal = B.upper normal := by
    simp [D, HalfOpenLatticeBox.axisSlab]
  have hDA : D.IsNestedIn A := by
    intro i
    by_cases hi : i = normal
    · subst i
      rw [hD.1, hD.2]
      exact H.nested normal
    · rw [(hDN i hi).1, (hDN i hi).2]
      exact ⟨le_rfl, (H.nested i).1.trans ((H.nested i).2.1.trans (H.nested i).2.2), le_rfl⟩
  have hLocal : DirectionalHoleAdmissible D B movie M g0 bound gap (.baseRun normal hn) := by
    refine ⟨?_, H.minimum_width, H.side_condition, ?_⟩
    · intro i
      by_cases hi : i = normal
      · subst i
        rw [hD.1, hD.2]
        exact ⟨le_rfl, (H.nested normal).2.1, le_rfl⟩
      · simpa only [(hDN i hi).1, (hDN i hi).2] using H.nested i
    · intro i
      by_cases hi : i = normal
      · subst i
        exact ⟨Or.inl hD.1.symm, Or.inl hD.2.symm⟩
      · simpa only [(hDN i hi).1, (hDN i hi).2] using H.boundary_gaps i
  obtain ⟨cut, hPhase, hCutUpper, hCutLower, hLeft, hRight, hDisjoint, hUnion⟩ :=
    hLocal.exists_fullSpan_baseRun_split hn hM hb hD.1.symm hD.2.symm hSpace
  rw [hD.2] at hCutUpper
  rw [hD.1] at hCutLower
  let L := B.axisSlab normal (B.lower normal) cut
  let R := B.axisSlab normal cut (B.upper normal)
  have hL0 : L.lower normal = B.lower normal ∧ L.upper normal = cut := by
    simp [L, HalfOpenLatticeBox.axisSlab]
  have hR0 : R.lower normal = cut ∧ R.upper normal = B.upper normal := by
    simp [R, HalfOpenLatticeBox.axisSlab]
  change DirectionalHoleAdmissible D L movie M g0 bound gap (.baseRun normal hn) at hLeft
  change DirectionalHoleAdmissible D R movie M g0 bound gap (.baseRun normal hn) at hRight
  have hNest (X : HalfOpenLatticeBox 4) (hX : X.IsNestedIn D) : X.IsNestedIn A :=
    fun i => ⟨(hDA i).1.trans (hX i).1, (hX i).2.1, (hX i).2.2.trans (hDA i).2.2⟩
  refine ⟨cut, hPhase, hCutUpper, hCutLower,
    ⟨hNest L hLeft.nested, hLeft.minimum_width, hLeft.side_condition, ?_⟩,
    ⟨hNest R hRight.nested, hRight.minimum_width, hRight.side_condition, ?_⟩,
    hDisjoint, hUnion⟩
  · intro i
    by_cases hi : i = normal
    · subst i
      have hWidth : (g0 : ℤ) ≤ B.upper normal - cut := by
        simpa only [hR0.1, hR0.2] using hRight.minimum_width normal
      rw [hL0.1, hL0.2]
      refine ⟨(H.boundary_gaps normal).1, Or.inr ?_⟩
      have hh : (DirectionalHoleKind.baseRun normal hn).requiredGap g0 gap normal = g0 := by
        simp [DirectionalHoleKind.requiredGap, hn]
      rw [hh]
      have hu := (H.nested normal).2.2
      omega
    · simpa only [(hDN i hi).1, (hDN i hi).2] using hLeft.boundary_gaps i
  · intro i
    by_cases hi : i = normal
    · subst i
      have hWidth : (g0 : ℤ) ≤ cut - B.lower normal := by
        simpa only [hL0.1, hL0.2] using hLeft.minimum_width normal
      rw [hR0.1, hR0.2]
      refine ⟨Or.inr ?_, (H.boundary_gaps normal).2⟩
      have hh : (DirectionalHoleKind.baseRun normal hn).requiredGap g0 gap normal = g0 := by
        simp [DirectionalHoleKind.requiredGap, hn]
      rw [hh]
      have hl := (H.nested normal).1
      omega
    · simpa only [(hDN i hi).1, (hDN i hi).2] using hRight.boundary_gaps i

end ContinuousRectangleTilings.DirectionalHoleAdmissible