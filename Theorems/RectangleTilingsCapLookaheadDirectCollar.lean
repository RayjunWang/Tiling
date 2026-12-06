import Theorems.RectangleTilingsCapDirectShell
import Theorems.RectangleTilingsStationaryCollarExports

/-! Restore a cap lookahead enclosure without introducing any port within it. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

/-- A lookahead box has an actually empty inner region. The cap fills
its entire volume positively through arbitrary fat heights. The inset
choice retains the same separation interface as a physical collar. -/
theorem TwoAxisCondition.exists_positive_capLookaheadCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ (B E : HalfOpenLatticeBox 3) (movie : Fin 4) (start : ℤ) (height : ℕ)
      (radius space : ℤ), cutoff ≤ height → E.IsNestedIn B → 0 ≤ space →
      (∀ j, (cutoff : ℤ) ≤ E.upper j - E.lower j ∧ 2 * space ≤ E.upper j - E.lower j) →
      (∃ i j, (i : Fin 3) ≠ j ∧ (M : ℤ) ∣ E.upper i - E.lower i ∧
        (M : ℤ) ∣ E.upper j - E.lower j) →
      ∃ F : HalfOpenLatticeBox 3, F.IsNestedIn E ∧ F.finsetCells = ∅ ∧
        (∀ Q : HalfOpenLatticeBox 3, Q.SeparatedBy E 0 → Q.SeparatedBy F space) ∧
        ∃ S : CapCollarPrimitives P M movie start height radius space E F, S.count = 0 := by
  obtain ⟨cutoff, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨cutoff, ?_⟩
  intro B E movie start height radius space hHeight hEB hSpace hWide hPeriod
  obtain ⟨i, j, hij, hi, hj⟩ := hPeriod
  let center (j : Fin 3) := E.lower j + space
  let F : HalfOpenLatticeBox 3 := ⟨center, center⟩
  have hN (j : Fin 3) : E.lower j ≤ F.lower j ∧ F.lower j ≤ F.upper j ∧ F.upper j ≤ E.upper j := by
    have hw := (hWide j).2
    change E.lower j ≤ E.lower j + space ∧ E.lower j + space ≤ E.lower j + space ∧
      E.lower j + space ≤ E.upper j
    omega
  have hZero : F.finsetCells = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h := (F.mem_finsetCells_iff u).mp hu 0
    change center 0 ≤ u 0 ∧ u 0 < center 0 at h
    omega
  have hPositive : FiniteRegionTiling P (extrudedRegion movie start height (E.finsetCells \ F.finsetCells)) := by
    rw [hZero, Finset.sdiff_empty, extrudedRegion_box]
    apply fill
    · intro j
      obtain h | ⟨q, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · subst j
        simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
          Int.ofNat_le.mpr hHeight
      · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using (hWide q).1
    · exact ⟨movie.succAbove i, movie.succAbove j, fun e => hij (Fin.succAbove_right_injective e),
        by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hi,
        by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hj⟩
  have hFperiod : (M : ℤ) ∣ F.upper 0 - F.lower 0 := by
    change (M : ℤ) ∣ center 0 - center 0
    rw [sub_self]
    exact dvd_zero _
  refine ⟨F, hN, hZero, ?_, CapCollarPrimitives.of_periodicShell E F hN ⟨0, hFperiod⟩ ⟨i, hi⟩ hPositive, rfl⟩
  intro Q hOutside
  obtain ⟨j, hj⟩ := hOutside
  refine ⟨j, ?_⟩
  change Q.upper j + space ≤ center j ∨ center j + space ≤ Q.lower j
  dsimp only [center]
  have h := (hWide j).2
  exact hj.imp (fun he => by omega) (fun he => by omega)

end ContinuousRectangleTilings

