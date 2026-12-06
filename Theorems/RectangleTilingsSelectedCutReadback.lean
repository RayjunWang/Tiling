import Theorems.RectangleTilingsPhasedCutReadback
import Theorems.RectangleTilingsSelectedGridMargin

/-! Discover actual regular-grid labels for selected native columns and escape bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K mesh width gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : SelectedPlacement J T R normal own start height B lower upper phase N K mesh width mesh gap margin length q y level spineY)

include S

theorem SelectedPlacement.source_lower_phase
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (i : κ) (j : Fin 2) :
    (T i).lower j ≡ B.lower j [ZMOD (mesh : ℤ)] := by
  apply (hRegular i).lower_modEq S.periodPositive
  intro k
  have hh := S.sourceFat i k
  have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr S.periodPositive
  omega

theorem SelectedPlacement.q_regular_cut_labels
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (hMargin : mesh ≤ margin)
    (i : κ) (j : Fin 2) :
    (∃ k ≤ regularBoxWidth B j / mesh, q i j = regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh k) ∧
      ∃ k ≤ regularBoxWidth B j / mesh, q i j + (mesh : ℤ) = regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh k := by
  have hBounds := S.native.columns i (Finset.mem_univ _) j
  have hm : (mesh : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hB (k : Fin 2) : (mesh : ℤ) ≤ B.upper k - B.lower k := by
    have hh := S.columnRoom k
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    omega
  apply regularIntervalCut_window_endpoints (B.lower j) (q i j) (regularBoxWidth B j) mesh S.periodPositive
    (hBounds.2.2.2.trans (S.source_lower_phase hRegular i j))
  · omega
  · rw [regularBoxWidth_cast B mesh hB j]
    omega

theorem SelectedPlacement.y_regular_cut_labels
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i))
    (hUpper : ∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1) (i : κ) :
    (∃ k ≤ regularBoxWidth B 1 / mesh, y i = regularIntervalCut (B.lower 1) (regularBoxWidth B 1) mesh k) ∧
      ∃ k ≤ regularBoxWidth B 1 / mesh, y i + (mesh : ℤ) = regularIntervalCut (B.lower 1) (regularBoxWidth B 1) mesh k := by
  have hLower : B.lower 1 ≤ y i := (S.native.escape.inside i (Finset.mem_univ _) 1 1).1
  have hB (k : Fin 2) : (mesh : ℤ) ≤ B.upper k - B.lower k := by
    have hh := S.columnRoom k
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    omega
  apply regularIntervalCut_window_endpoints (B.lower 1) (y i) (regularBoxWidth B 1) mesh S.periodPositive
    ((S.native.escape.phase i (Finset.mem_univ _)).trans (S.source_lower_phase hRegular i 1)) hLower
  rw [regularBoxWidth_cast B mesh hB 1]
  have hh := hUpper i
  omega

theorem SelectedPlacement.common_regular_cut_labels
    (hPhase : phase ≡ lower [ZMOD (mesh : ℤ)]) (hMargin : mesh ≤ margin) :
    (∃ k ≤ (upper - lower).toNat / mesh, level = regularIntervalCut lower (upper - lower).toNat mesh k) ∧
      ∃ k ≤ (upper - lower).toNat / mesh, level + (length : ℤ) = regularIntervalCut lower (upper - lower).toNat mesh k := by
  have hm : (mesh : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hl := S.commonLower
  have hu := S.commonUpper
  have hOrder : 0 ≤ upper - lower := by omega
  have hWidth : (((upper - lower).toNat : ℕ) : ℤ) = upper - lower := Int.toNat_of_nonneg hOrder
  constructor
  · apply regularIntervalCut_exists_of_phase lower level (upper - lower).toNat mesh S.periodPositive
      (S.commonPhase.trans hPhase) (by omega)
    rw [hWidth]
    omega
  · apply regularIntervalCut_exists_of_phase lower (level + length) (upper - lower).toNat mesh S.periodPositive
      (S.commonEndPhase.trans hPhase) (by omega)
    rw [hWidth]
    omega

end ContinuousRectangleTilings.PrivateWrapper
