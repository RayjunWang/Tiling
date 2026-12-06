import Theorems.RectangleTilingsCollectorRegularPrimitives

/-! A selected collector is on the target's fine regular grid when its
mesh is a multiple of that grid scale and its actual source rooms are on
the fine grid. The actual upper remainder strip is kept in all readbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_multiple_window (start x : ℤ) (N C a : ℕ)
    (hC : 0 < C) (hA : C ∣ a) (hPhase : x ≡ start [ZMOD (C : ℤ)])
    (hLower : start ≤ x) (hUpper : x + (a : ℤ) + C ≤ start + N) :
    (∃ k ≤ N / C, x = regularIntervalCut start N C k) ∧
      ∃ k ≤ N / C, x + (a : ℤ) = regularIntervalCut start N C k := by
  have hZero : (a : ℤ) ≡ 0 [ZMOD (C : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hA)
  refine ⟨regularIntervalCut_exists_of_phase start x N C hC hPhase hLower (by omega), ?_⟩
  exact regularIntervalCut_exists_of_phase start (x + a) N C hC
    (by simpa only [add_zero] using hPhase.add hZero) (by omega) hUpper

theorem PrivateWrapper.SelectedPlacement.collector_transverse_regularEndpoints {κ ι : Type} [Fintype κ]
    {C mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N K mesh width mesh gap margin length q y level spineY)
    (hC : 0 < C) (hMesh : C ∣ mesh) (hMarginPeriod : C ∣ margin) (hMargin : C ≤ margin)
    (hT : ∀ i, HasRegularEndpoints B C (T i))
    (hUpper : ∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1)
    (left right : ℤ) (hLeft : RegularCutAt B C 0 left) (hRight : RegularCutAt B C 0 right) :
    ∀ v, HasRegularEndpoints B C (RodPrivateColumns.transverse
      (PrivateWrapper.cell mesh T q y start height level length left right spineY v)) := by
  have hCM : C ≤ mesh := Nat.le_of_dvd S.periodPositive hMesh
  have hDiv : (C : ℤ) ∣ (mesh : ℤ) := Int.natCast_dvd_natCast.mpr hMesh
  have hCMInt : (C : ℤ) ≤ mesh := Int.ofNat_le.mpr hCM
  have hMarginInt : (C : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hB (j : Fin 2) : (C : ℤ) ≤ B.upper j - B.lower j := by
    have hh := S.columnRoom j
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    omega
  have hSourcePhase (i : κ) (j : Fin 2) : (T i).lower j ≡ B.lower j [ZMOD (C : ℤ)] := by
    apply (hT i).lower_modEq hC
    intro k
    have hh := S.sourceFat i k
    have hm := Int.natCast_pos.mpr S.periodPositive
    omega
  have hQ (i : κ) (j : Fin 2) : RegularCutAt B C j (q i j) ∧
      RegularCutAt B C j (q i j + (mesh : ℤ)) := by
    have hb := S.native.columns i (Finset.mem_univ _) j
    apply regularIntervalCut_multiple_window (B.lower j) (q i j) (regularBoxWidth B j) C mesh hC hMesh
      ((hb.2.2.2.of_dvd hDiv).trans (hSourcePhase i j))
    · omega
    · rw [regularBoxWidth_cast B C hB j]
      omega
  have hY (i : κ) : RegularCutAt B C 1 (y i) ∧ RegularCutAt B C 1 (y i + (mesh : ℤ)) := by
    have hl := (S.native.escape.inside i (Finset.mem_univ _) 1 1).1
    have hu := hUpper i
    apply regularIntervalCut_multiple_window (B.lower 1) (y i) (regularBoxWidth B 1) C mesh hC hMesh
      (((S.native.escape.phase i (Finset.mem_univ _)).of_dvd hDiv).trans (hSourcePhase i 1)) hl
    rw [regularBoxWidth_cast B C hB 1]
    omega
  have hMarginZero : (margin : ℤ) ≡ 0 [ZMOD (C : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hMarginPeriod)
  have hSpinePhase : spineY ≡ B.lower 1 [ZMOD (C : ℤ)] :=
    (S.spinePhase.of_dvd hDiv).trans (by simpa only [add_zero] using (Int.ModEq.refl (B.lower 1)).add hMarginZero)
  have hSpine : RegularCutAt B C 1 spineY ∧ RegularCutAt B C 1 (spineY + (mesh : ℤ)) := by
    have hl := S.spineLower
    have hu := S.spineUpper
    apply regularIntervalCut_multiple_window (B.lower 1) spineY (regularBoxWidth B 1) C mesh hC hMesh hSpinePhase
    · omega
    · rw [regularBoxWidth_cast B C hB 1]
      omega
  exact PrivateWrapper.cell_transverse_regularEndpoints T q y start height level length left right spineY
    hT hQ hY hLeft hRight hSpine

end ContinuousRectangleTilings
