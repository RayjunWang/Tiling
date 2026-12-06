import Theorems.RectangleTilingsPrivateCollectorProducerAvoidance
import Theorems.RectangleTilingsWholeFingerMiddleCharge

/-! The smaller collector is neutral from its actual phased normal cuts.
No positivity or charge assumption on its individual incoming groups is used. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.box_charge_zero_of_phased_side {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (C : HalfOpenLatticeBox 3) (axis : Fin 3)
    (hPeriod : (M : ℤ) ∣ C.upper axis - C.lower axis) : finiteRegionCharge P C.finsetCells = 0 := by
  classical
  by_cases hOrder : ∀ j, C.lower j ≤ C.upper j
  · exact hP.finiteRegionCharge_periodicSide_three M hM C hOrder axis hPeriod
  · push Not at hOrder
    obtain ⟨j, hj⟩ := hOrder
    have he : C.finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hb := (C.mem_finsetCells_iff u).mp hu j
      omega
    rw [he]
    simp [finiteRegionCharge]

namespace PrivateWrapper

theorem SelectedPlacement.cell_normal_bounds {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (hSource : ∀ i, lower ≤ start i ∧ start i + (height i : ℤ) ≤ upper) :
    ∀ v, lower ≤ (cell mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY v).lower 0 ∧
      (cell mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY v).upper 0 ≤ upper := by
  have hl : lower ≤ level := by have h := S.commonLower; omega
  have hh : level + (length : ℤ) ≤ upper := by have h := S.commonUpper; omega
  intro v
  cases v with
  | inl p => exact hSource p.1
  | inr v =>
    cases v with
    | inl i =>
      change lower ≤ columnStart start level i ∧ columnStart start level i + (columnHeight start height level length i : ℤ) ≤ upper
      rw [columnHeight_cast]
      dsimp only [columnStart, columnFinish]
      have hs := hSource i
      exact ⟨le_min hs.1 hl, by omega⟩
    | inr v => cases v <;> exact ⟨hl, hh⟩

theorem SelectedPlacement.arena_charge_zero_of_source_phases {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (hPeriodMesh : M ∣ mesh)
    (hSource : ∀ i, lower ≤ start i ∧ start i + (height i : ℤ) ≤ upper)
    (hPhase : ∀ i, start i ≡ phase [ZMOD (M : ℤ)] ∧ start i + (height i : ℤ) ≡ phase [ZMOD (M : ℤ)]) :
    finiteRegionCharge P (arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY) = 0 := by
  classical
  let C := cell mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY
  have hPhases := cell_clipped_normal_phases M mesh T q y start height level length
    (leftEdge B margin) (rightEdge B margin) spineY lower upper phase
    (fun i => by simpa only [max_eq_right (hSource i).1, min_eq_right (hSource i).2] using hPhase i)
    (by have h := S.commonLower; omega) (by have h := S.commonUpper; omega)
    (S.commonPhase.of_dvd (Int.natCast_dvd_natCast.mpr hPeriodMesh))
    (S.commonEndPhase.of_dvd (Int.natCast_dvd_natCast.mpr hPeriodMesh))
  have hBounds := S.cell_normal_bounds hSource
  have hCellZero (v) : finiteRegionCharge P (C v).finsetCells = 0 := by
    apply hP.box_charge_zero_of_phased_side M hM (C v) 0
    have hp := hPhases v
    simpa only [max_eq_right (hBounds v).1, min_eq_right (hBounds v).2] using
      Int.modEq_iff_dvd.mp (hp.1.trans hp.2.symm)
  unfold arena finiteRegionCharge
  rw [Finset.sum_biUnion (fun i _ j _ hij => S.cells_disjoint (fun i j => (S.sourceInside i j).2.1) hij)]
  exact Finset.sum_eq_zero (fun v _ => hCellZero v)

theorem collector_residual_zero_of_incoming_zero {P : Finset (Box 3)} {arena incoming : Finset (Site 3)}
    (hInside : incoming ⊆ arena) (hArena : finiteRegionCharge P arena = 0)
    (hIncoming : finiteRegionCharge P incoming = 0) : finiteRegionCharge P (arena \ incoming) = 0 := by
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hInside, hArena, hIncoming, sub_self]

end PrivateWrapper
end ContinuousRectangleTilings
