import Theorems.RectangleTilingsNativeRegularEndpoints
import Theorems.RectangleTilingsPrivateColumnComb
import Theorems.RectangleTilingsPrivateWrapper

/-! Every lateral endpoint of the actual collector belongs to the same
regular grid, including a nondivisible final ambient cell. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

theorem RegularCutAt.of_coarser_grid {d C mesh : ℕ} {B : HalfOpenLatticeBox d} {j : Fin d} {x : ℤ}
    (hC : 0 < C) (hMesh : 0 < mesh) (hDiv : C ∣ mesh) (hx : RegularCutAt B mesh j x) :
    RegularCutAt B C j x := by
  obtain ⟨k, hk, hx⟩ := hx
  let N := regularBoxWidth B j
  by_cases hi : k < N / mesh
  · have hMul : (k + 1) * mesh ≤ N := (Nat.le_div_iff_mul_le hMesh).mp (by omega)
    have hMulInt : ((k : ℤ) + 1) * mesh ≤ (N : ℤ) := by exact_mod_cast hMul
    have hCm : (C : ℤ) ≤ mesh := Int.ofNat_le.mpr (Nat.le_of_dvd hMesh hDiv)
    have hPhase := (regularIntervalCut_modEq_of_lt (B.lower j) N mesh k hi).of_dvd
      (Int.natCast_dvd_natCast.mpr hDiv)
    rw [hx]
    apply regularIntervalCut_exists_of_phase (B.lower j) _ N C hC hPhase
    · rw [regularIntervalCut, if_pos hi]
      have hh : (0 : ℤ) ≤ ((k * mesh : ℕ) : ℤ) := Int.natCast_nonneg _
      omega
    · rw [regularIntervalCut, if_pos hi]
      push_cast
      nlinarith
  · refine ⟨N / C, le_rfl, ?_⟩
    rw [regularIntervalCut_end]
    rw [hx, regularIntervalCut, if_neg hi]

theorem HasRegularEndpoints.of_coarser_grid {d C mesh : ℕ} {B R : HalfOpenLatticeBox d}
    (hC : 0 < C) (hMesh : 0 < mesh) (hDiv : C ∣ mesh)
    (h : HasRegularEndpoints B mesh R) : HasRegularEndpoints B C R := by
  apply HasRegularEndpoints.of_cutAt
  · intro j
    obtain ⟨l, hl, r, hr, hL, hU⟩ := h j
    exact RegularCutAt.of_coarser_grid hC hMesh hDiv ⟨l, hl, hL⟩
  · intro j
    obtain ⟨l, hl, r, hr, hL, hU⟩ := h j
    exact RegularCutAt.of_coarser_grid hC hMesh hDiv ⟨r, hr, hU⟩

theorem PrivateColumnComb.stem_regularEndpoints {B : HalfOpenLatticeBox 2} {C a : ℕ} {q : Site 2} {s : ℤ}
    (hQ : ∀ j, RegularCutAt B C j (q j) ∧ RegularCutAt B C j (q j + (a : ℤ)))
    (hS : RegularCutAt B C 1 s ∧ RegularCutAt B C 1 (s + (a : ℤ))) :
    HasRegularEndpoints B C (PrivateColumnComb.stem a q s) := by
  apply HasRegularEndpoints.of_cutAt
  all_goals
    intro j
    unfold PrivateColumnComb.stem
    split_ifs <;> fin_cases j <;> simp only [TerminalEscapePartition.rectangle]
  all_goals first | exact (hQ 0).1 | exact (hQ 0).2 | exact (hQ 1).1 | exact (hQ 1).2 | exact hS.1 | exact hS.2

theorem PrivateColumnComb.spine_regularEndpoints {B : HalfOpenLatticeBox 2} {C a : ℕ} {left right s : ℤ}
    (hL : RegularCutAt B C 0 left) (hR : RegularCutAt B C 0 right)
    (hS : RegularCutAt B C 1 s ∧ RegularCutAt B C 1 (s + (a : ℤ))) :
    HasRegularEndpoints B C (PrivateColumnComb.spine a left right s) := by
  apply HasRegularEndpoints.of_cutAt
  all_goals
    intro j
    fin_cases j <;> simp only [PrivateColumnComb.spine, TerminalEscapePartition.rectangle]
  · exact hL
  · exact hS.1
  · exact hR
  · exact hS.2

theorem PrivateWrapper.cell_transverse_regularEndpoints {κ : Type} [Fintype κ]
    {B : HalfOpenLatticeBox 2} {C a : ℕ} (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right spineY : ℤ)
    (hT : ∀ i, HasRegularEndpoints B C (T i))
    (hQ : ∀ i j, RegularCutAt B C j (q i j) ∧ RegularCutAt B C j (q i j + (a : ℤ)))
    (hY : ∀ i, RegularCutAt B C 1 (y i) ∧ RegularCutAt B C 1 (y i + (a : ℤ)))
    (hL : RegularCutAt B C 0 left) (hR : RegularCutAt B C 0 right)
    (hS : RegularCutAt B C 1 spineY ∧ RegularCutAt B C 1 (spineY + (a : ℤ))) :
    ∀ v, HasRegularEndpoints B C (RodPrivateColumns.transverse
      (PrivateWrapper.cell a T q y start height level length left right spineY v)) := by
  intro v
  cases v with
  | inl p => exact TerminalEscapePartition.primitive_regularEndpoints (hT p.1) (hQ p.1) (hY p.1) p.2.val
  | inr v =>
    cases v with
    | inl i =>
      apply HasRegularEndpoints.of_cutAt
      · intro j
        exact (hQ i j).1
      · intro j
        exact (hQ i j).2
    | inr v =>
      cases v with
      | inl i => exact PrivateColumnComb.stem_regularEndpoints (hQ i) hS
      | inr u => exact PrivateColumnComb.spine_regularEndpoints hL hR hS

end ContinuousRectangleTilings
