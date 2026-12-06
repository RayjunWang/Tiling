import Theorems.RectangleTilingsWholeNativeSpineCatalogue
import Theorems.RectangleTilingsNativeRegularEndpoints
import Theorems.RectangleTilingsFixedMeshRodGridReadback

/-! Every endpoint of the selected coarse spine is a cut in the original
fine lateral grid. The two rim endpoints use their actual phases. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

theorem RegularCutAt.mem_insetFineGrid {d coarse fine : ℕ} {A B : HalfOpenLatticeBox d}
    {j : Fin d} {x phase : ℤ} (hx : RegularCutAt B coarse j x)
    (hB : B.lower j ≤ B.upper j)
    (hWalls : (fine : ℤ) ≤ B.lower j - A.lower j ∧ (fine : ℤ) ≤ A.upper j - B.upper j)
    (hPhase : B.lower j ≡ phase [ZMOD (fine : ℤ)] ∧ B.upper j ≡ phase [ZMOD (fine : ℤ)])
    (hDiv : fine ∣ coarse) :
    x ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase fine := by
  obtain ⟨k, hk, rfl⟩ := hx
  let n := regularBoxWidth B j
  have hn : (n : ℤ) = B.upper j - B.lower j := Int.toNat_of_nonneg (sub_nonneg.mpr hB)
  by_cases hl : k < n / coarse
  · have hkc : k * coarse ≤ n := (Nat.mul_le_mul_right _ hk).trans (Nat.div_mul_le_self _ _)
    have hle : ((k * coarse : ℕ) : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hkc
    have hnonneg : (0 : ℤ) ≤ ((k * coarse : ℕ) : ℤ) := Int.natCast_nonneg _
    have hd : fine ∣ k * coarse := hDiv.trans (dvd_mul_left coarse k)
    have hZero : ((k * coarse : ℕ) : ℤ) ≡ 0 [ZMOD (fine : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hd)
    rw [regularIntervalCut, if_pos hl]
    exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ (by simpa only [add_zero] using hPhase.1.add hZero)
      (by omega) (by omega)
  · have he : k = n / coarse := le_antisymm hk (Nat.le_of_not_gt hl)
    rw [show k = regularBoxWidth B j / coarse from he, regularIntervalCut_end]
    change B.lower j + (n : ℤ) ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase fine
    rw [hn, add_sub_cancel]
    exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hPhase.2 (by omega) (by omega)

theorem wholeNativeSpineCatalogue_fineGrid {ζ κ σ : Type}
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (lo hi : ℤ) (phase : Site 3)
    (spine : ζ → HalfOpenLatticeBox 3) (native : κ → HalfOpenLatticeBox 3)
    (relay : σ → Fin 4 → HalfOpenLatticeBox 3) (coarse fine : ℕ)
    (hB : ∀ j, B.lower j ≤ B.upper j)
    (hWalls : ∀ j : Fin 2, (fine : ℤ) ≤ B.lower j - A.lower j.succ ∧ (fine : ℤ) ≤ A.upper j.succ - B.upper j)
    (hPhase : ∀ j : Fin 2, B.lower j ≡ phase j.succ [ZMOD (fine : ℤ)] ∧
      B.upper j ≡ phase j.succ [ZMOD (fine : ℤ)])
    (hDiv : fine ∣ coarse)
    (hCore : ∀ i, HasRegularEndpoints B coarse (tailLatticeBox (spine i))) :
    let cuts := fun j => wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine
    (∀ i, ∀ j ≠ (0 : Fin 3), (native i).lower j ∈ cuts j ∧ (native i).upper j ∈ cuts j) →
    (∀ i v, ∀ j ≠ (0 : Fin 3), (relay i v).lower j ∈ cuts j ∧ (relay i v).upper j ∈ cuts j) →
    ∀ (i : ζ ⊕ (κ ⊕ (σ × Fin 4))), ∀ j ≠ (0 : Fin 3),
      (wholeNativeSpineCell spine native relay lo hi i).lower j ∈ cuts j ∧
      (wholeNativeSpineCell spine native relay lo hi i).upper j ∈ cuts j := by
  intro cuts hNative hRelay i j hj
  rcases i with i | (i | ⟨i, v⟩)
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    obtain ⟨l, hl, u, hu, hLo, hHi⟩ := hCore i k
    have hCutL : RegularCutAt B coarse k ((tailLatticeBox (spine i)).lower k) := ⟨l, hl, hLo⟩
    have hCutU : RegularCutAt B coarse k ((tailLatticeBox (spine i)).upper k) := ⟨u, hu, hHi⟩
    exact ⟨hCutL.mem_insetFineGrid (A := tailLatticeBox A) (phase := phase k.succ)
      (hB k) (hWalls k) (hPhase k) hDiv,
      hCutU.mem_insetFineGrid (A := tailLatticeBox A) (phase := phase k.succ)
        (hB k) (hWalls k) (hPhase k) hDiv⟩
  · simpa only [wholeNativeSpineCell, Sum.elim_inr, Sum.elim_inl, phaseNormalClip,
      HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hNative i j hj
  · exact hRelay i v j hj

end ContinuousRectangleTilings

