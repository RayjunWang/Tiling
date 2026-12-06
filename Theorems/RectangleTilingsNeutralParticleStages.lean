import Theorems.RectangleTilingsTileReplacementStages

/-!
# Positive birth and death stages

Full rows and columns have a periodic transverse side. A phase-zero
particle has a positive periodic type.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open SparseDetourStages

/-- A neutral carrier with a periodic transverse side permits every
central type. A period-divisible type suffices for any thick carrier. -/
theorem exists_neutralBirthDeathStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (base F : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (start : ℤ) (H height : ℕ),
      let obstacles := T.biUnion fun t => (stationary t).finsetCells
      StageGeometry C base T stationary F →
      (∀ i, (C : ℤ) ≤ F.upper i - F.lower i) →
      (M : ℕ) ∣ H → height ≤ H → C ≤ height → C ≤ H - height →
      ((M : ℕ) ∣ height ∨ ∃ i, ((M : ℕ) : ℤ) ∣ F.upper i - F.lower i) →
      FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
        start H 0 (H - height)) ∧
      FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
        start H height 0) := by
  obtain ⟨CB, hCB, hbackground⟩ := exists_fixedFootprintStage_threshold hP M hM
  obtain ⟨CK, hblock⟩ := exists_periodicParticleBlock_threshold hP M hM
  let C := max CB CK
  have hBC : CB ≤ C := le_max_left _ _
  have hKC : CK ≤ C := le_max_right _ _
  refine ⟨C, hCB.trans_le hBC, ?_⟩
  intro ι base F T stationary start H height
  dsimp only
  intro hG hF hH hle hlow hhigh hneutral
  have hwB (i : Fin 2) : (CB : ℤ) ≤ F.upper i - F.lower i :=
    (Int.ofNat_le.mpr hBC).trans (hF i)
  have hwK (i : Fin 2) : (CK : ℤ) ≤ F.upper i - F.lower i :=
    (Int.ofNat_le.mpr hKC).trans (hF i)
  have hborn := hblock F start height hwK (hKC.trans hlow) hneutral
  have hdied := hblock F (start + (height : ℤ)) (H - height) hwK (hKC.trans hhigh)
    (hneutral.imp (fun hn => Nat.dvd_sub hH hn) id)
  refine ⟨hbackground base F T stationary start H 0 height (hG.mono hBC) hwB hH (Nat.zero_le _) hle ?_,
    ?_⟩
  · simpa using hborn
  · simpa using hbackground base F T stationary start H height H (hG.mono hBC) hwB hH hle le_rfl hdied

private def rowOffset (M : ℕ+) (axis : Fin 2) (k : Fin (M : ℕ)) : Offset (axisBar axis M) :=
  fun j => if h : j = axis then Fin.cast (by subst j; simp) k else ⟨0, (axisBar axis M j).pos⟩

private def rowOffsetEquiv (M : ℕ+) (axis : Fin 2) : Fin (M : ℕ) ≃ Offset (axisBar axis M) where
  toFun := rowOffset M axis
  invFun o := Fin.cast (by simp) (o axis)
  left_inv k := by
    apply Fin.ext
    simp [rowOffset]
  right_inv o := by
    funext j
    apply Fin.ext
    by_cases h : j = axis
    · subst j
      simp [rowOffset]
    · have ho := (o j).isLt
      have hw : (axisBar axis M j : ℕ) = 1 := by simp [axisBar_other h]
      have ho' : (o j).val < 1 := ho.trans_le (le_of_eq hw)
      simpa [rowOffset, h] using (show (o j).val = 0 by omega).symm

private theorem rowOffset_vector (M : ℕ+) (axis : Fin 2) (k : Fin (M : ℕ)) :
    offsetVector (rowOffsetEquiv M axis k) = Pi.single axis (k.val : ℤ) := by
  funext j
  by_cases h : j = axis
  · subst j
    simp [rowOffsetEquiv, rowOffset, offsetVector]
  · simp [rowOffsetEquiv, rowOffset, offsetVector, h]

private theorem anchorAtHeight_add_transverse (p : Site 2) (z : ℤ) (axis : Fin 2) (x : ℤ) :
    anchorAtHeight (p + Pi.single axis x) z =
      anchorAtHeight p z + Pi.single axis.succ x := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · by_cases h : i = axis
    · subst i
      simp
    · have h' : i.succ ≠ axis.succ := fun he => h (Fin.succ_injective _ he)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

theorem physicalRow_inventory (M : ℕ+) (axis : Fin 2) (p : Site 2) (a height : ℕ) (z : ℤ)
    (ha : Nat.ModEq (M : ℕ) a 1) (hz : (height : ℤ) ≡ z [ZMOD (M : ℕ)]) :
    placedInventory M (Finset.univ : Finset (Offset (axisBar axis M)))
      (fun o => ⟨macroCellAnchor p a o, height⟩) = phaseRow M axis (anchorAtHeight p z) := by
  rw [placedInventory_eq_sum]
  simp_rw [macroCell_kind_eq_unitPhase M a ha p _ height z hz]
  rw [← (rowOffsetEquiv M axis).sum_comp
    (fun o => ({atom M (anchorAtHeight (p + offsetVector o) z)} : Inventory M))]
  simp_rw [rowOffset_vector, anchorAtHeight_add_transverse]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ => inventoryAtom M (anchorAtHeight p z + Pi.single axis.succ (k : ℤ))) (M : ℕ)

/-- The row or column macro-packet with canonical positive type can
be born or die in a period-aligned four-period stage. -/
theorem exists_lineReplacement_stage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (base : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (axis : Fin 2) (p : Site 2) (a : ℕ) (start z : ℤ),
      let F := macroGridBox p a (axisBar axis M)
      let H := 4 * (M : ℕ)
      let height := canonicalHeight M z
      let obstacles := T.biUnion fun t => (stationary t).finsetCells
      StageGeometry C base T stationary F → C ≤ a → C ≤ (M : ℕ) →
      FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
        start H 0 (H - height)) ∧
      FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
        start H height 0) := by
  obtain ⟨C, hC, hfill⟩ := exists_neutralBirthDeathStage_threshold hP M hM
  refine ⟨C, hC, ?_⟩
  intro ι base T stationary axis p a start z
  dsimp only
  intro hG ha hperiod
  have hz := canonicalHeight_range M z
  have hw (i : Fin 2) : (C : ℤ) ≤
      (macroGridBox p a (axisBar axis M)).upper i - (macroGridBox p a (axisBar axis M)).lower i :=
    (Int.ofNat_le.mpr ha).trans (macroGrid_thick p a (axisBar axis M) i)
  have hperiodic : ((M : ℕ) : ℤ) ∣
      (macroGridBox p a (axisBar axis M)).upper axis - (macroGridBox p a (axisBar axis M)).lower axis := by
    have hdiv : ((M : ℕ) : ℤ) ∣ ((a * (M : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_left (M : ℕ) a
    change ((M : ℕ) : ℤ) ∣ p axis + ((a * (axisBar axis M axis : ℕ) : ℕ) : ℤ) - p axis
    rwa [add_sub_cancel_left, axisBar_same]
  exact hfill base (macroGridBox p a (axisBar axis M)) T stationary start
    (4 * (M : ℕ)) (canonicalHeight M z) hG hw (dvd_mul_left _ _) (by omega)
    (hperiod.trans hz.1) (by omega) (Or.inr ⟨axis, hperiodic⟩)

/-- Phase zero is represented by a real, positive-height column of type M. -/
theorem phaseZero_kind (M : ℕ+) (p : Site 2) :
    (PlacedParticle.mk p (M : ℕ)).kind M = atom M (anchorAtHeight p 0) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact phase_congr M (Int.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem exists_phaseZeroReplacement_stage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (base : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (p : Site 2) (a : ℕ) (start : ℤ),
      let F := runGeometryBox p (fun _ => a)
      let H := 4 * (M : ℕ)
      let obstacles := T.biUnion fun t => (stationary t).finsetCells
      StageGeometry C base T stationary F → C ≤ a → C ≤ (M : ℕ) →
      FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
        start H 0 (H - (M : ℕ))) ∧
      FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
        start H (M : ℕ) 0) := by
  obtain ⟨C, hC, hfill⟩ := exists_neutralBirthDeathStage_threshold hP M hM
  refine ⟨C, hC, ?_⟩
  intro ι base T stationary p a start
  dsimp only
  intro hG ha hperiod
  have hw (i : Fin 2) : (C : ℤ) ≤ (p i + (a : ℤ)) - p i := by
    rw [add_sub_cancel_left]
    exact_mod_cast ha
  exact hfill base (runGeometryBox p (fun _ => a)) T stationary start
    (4 * (M : ℕ)) (M : ℕ) hG hw (dvd_mul_left _ _) (by omega)
    hperiod (by omega) (Or.inl (dvd_refl _))

end ContinuousRectangleTilings.TypedParticle
