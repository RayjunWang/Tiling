import Theorems.RectangleTilingsFixedMeshRodGridReadback
import Theorems.RectangleTilingsClippedTerminalFatness

/-! A regular native construction can use a box inside the actual
phase chart. Its two edges and all coarser interior cuts belong to
the same wall-trimmed cut set. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_wallTrimmedAlignedCore {d : ℕ} (A : HalfOpenLatticeBox d) (phase : Site d)
    (mesh coarse : ℕ) (hMesh : 0 < mesh)
    (hRoom : ∀ j, ((coarse + 4 * mesh : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    ∃ B : HalfOpenLatticeBox d, B.IsNestedIn A ∧
      (∀ j, (coarse : ℤ) ≤ B.upper j - B.lower j) ∧
      (∀ j, (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j) ∧
      (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) ∧
      (∀ j, B.lower j - A.lower j < (2 * mesh : ℕ) ∧ A.upper j - B.upper j < (2 * mesh : ℕ)) := by
  have interval (j : Fin d) : ∃ lo hi : ℤ,
      lo ≡ phase j [ZMOD (mesh : ℤ)] ∧ hi ≡ phase j [ZMOD (mesh : ℤ)] ∧
      A.lower j + (mesh : ℤ) ≤ lo ∧ lo < A.lower j + (mesh : ℤ) + (mesh : ℤ) ∧
      A.upper j - (mesh : ℤ) - (mesh : ℤ) < hi ∧ hi ≤ A.upper j - (mesh : ℤ) := by
    let x := A.lower j + (mesh : ℤ)
    let y := A.upper j - (mesh : ℤ)
    obtain ⟨hi, lo, hHi, hLo, h₁, h₂, h₃, h₄⟩ := exists_phasePadding_endpoints mesh hMesh (phase j) y x 0
    simp only [Nat.cast_zero, sub_zero, add_zero] at h₁ h₂ h₃ h₄
    exact ⟨lo, hi, hLo, hHi, h₃, h₄, h₁, h₂⟩
  choose lo hi hlo hhi hla hlb hua hub using interval
  let B : HalfOpenLatticeBox d := ⟨lo, hi⟩
  have hm := Int.natCast_pos.mpr hMesh
  have hc : (0 : ℤ) ≤ coarse := Int.natCast_nonneg _
  have hSize (j : Fin d) : (coarse : ℤ) ≤ hi j - lo j := by
    have h := hRoom j
    push_cast at h
    have hL := hlb j
    have hU := hua j
    omega
  refine ⟨B, ?_, hSize, ?_, fun j => ⟨hlo j, hhi j⟩, ?_⟩
  · intro j
    change A.lower j ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ A.upper j
    have h₁ := hla j
    have h₂ := hub j
    have h₃ := hSize j
    omega
  · intro j
    change (mesh : ℤ) ≤ lo j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - hi j
    have h₁ := hla j
    have h₂ := hub j
    omega
  · intro j
    change lo j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - hi j < ((2 * mesh : ℕ) : ℤ)
    push_cast
    have h₁ := hlb j
    have h₂ := hua j
    omega

theorem HasRegularEndpoints.wallTrimmed_of_alignedCore {d mesh coarse : ℕ}
    {A B R : HalfOpenLatticeBox d} {phase : Site d}
    (hR : HasRegularEndpoints B coarse R) (hDiv : mesh ∣ coarse)
    (hFit : R.IsNestedIn B)
    (hB : ∀ j, (coarse : ℤ) ≤ B.upper j - B.lower j)
    (hInset : ∀ j, (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j)
    (hPhase : ∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) :
    ∀ j, R.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh ∧
      R.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh := by
  intro j
  have cutPhase (k : ℕ) :
      regularIntervalCut (B.lower j) (regularBoxWidth B j) coarse k ≡ phase j [ZMOD (mesh : ℤ)] := by
    by_cases h : k < regularBoxWidth B j / coarse
    · rw [regularIntervalCut, if_pos h]
      have hd : mesh ∣ k * coarse := hDiv.trans (dvd_mul_left _ _)
      have hDz : (mesh : ℤ) ∣ ((k * coarse : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      simpa only [add_zero] using (hPhase j).1.add (Int.modEq_zero_iff_dvd.mpr hDz)
    · rw [regularIntervalCut, if_neg h, regularBoxWidth_cast B coarse hB j, add_sub_cancel]
      exact (hPhase j).2
  obtain ⟨l, _, u, _, hl, hu⟩ := hR j
  have hL := (hFit j).1
  have hU := (hFit j).2.2
  have hRorder := (hFit j).2.1
  have hInsets := hInset j
  exact ⟨wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ (hl.symm ▸ cutPhase l) (by omega) (by omega),
    wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ (hu.symm ▸ cutPhase u) (by omega) (by omega)⟩

end ContinuousRectangleTilings
