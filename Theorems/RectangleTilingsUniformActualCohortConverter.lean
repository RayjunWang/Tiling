import Theorems.RectangleTilingsUniformAuxiliaryCap

/-! Positive literal cohort conversion with a uniform number of final exports. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

private theorem modEq_one_when_added_multiple (d n : ℕ) (hd : d ∣ n) : Nat.ModEq d (1 + n) 1 := by
  change (1 + n) % d = 1 % d
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

/-- Actual periodic-core cohorts have a positive literal-height
conversion from the prepared geometry and the physical output arrays.
Both fillings are constructed, and the cap uses a compressed
representative, so its number of final exports is uniform. -/
theorem TwoAxisCondition.exists_uniform_positiveLiteralCohortConverter_of_actualChart_scaleFirst {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (scaleFloor : ℕ) :
    ∃ lower upper scale : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < scale ∧ scaleFloor ≤ scale ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ∀ shellBound coreBound arrayBound : ℕ,
        ∃ fat margin exportBound : ℕ, 0 < fat ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {Lyt : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch Lyt}
        (X : ProtectedCohortExterior Lyt branch)
        (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window),
        Fintype.card X.Slot ≤ shellBound → Fintype.card (X.UpperSlot chart) ≤ coreBound → (fat : ℤ) ≤ g →
        ∀ (root cap : V), (∀ v, Relation.ReflTransGen Lyt.roomAdjacent root v) →
        ∀ (start cut : ℤ) (height clearance : ℕ), margin ≤ clearance →
          start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) → (M : ℕ) ∣ height →
          (core : CohortCoreCover M lower X.lowerCore) →
          finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) X.physicalInput = 0 →
          finiteRegionCharge (periodPalette M) X.arena = 0 →
          ∀ A : PhysicalCohortArrayPattern P M i X.physicalInput (Lyt.roomCore cap)
            scale clearance (cut - start).toNat arrayBound,
          ∃ cover : AuxiliaryBasePrimitiveCover M upper exportBound (X.inner \ A.region),
            ∃ exports : Fin cover.count → HalfOpenLatticeBox 4,
              let top := start + (height : ℤ)
              let ports := Finset.univ.biUnion fun t => (exports t).finsetCells
              (∀ t, let support := i.succAbove (cover.normal t)
                (exports t).lower support = (cover.box t).lower (cover.normal t) ∧
                (exports t).upper support = (cover.box t).upper (cover.normal t) ∧
                (exports t).upper i = top ∧
                ∀ j ≠ support, 0 < (exports t).upper j - (exports t).lower j ∧
                  (exports t).upper j - (exports t).lower j ≤ (upper : ℤ)) ∧
              Pairwise (fun t s => Disjoint (exports t).finsetCells (exports s).finsetCells) ∧
              ports ⊆ literalTailRegion i cut top (X.inner \ A.region) ∧
              FiniteRegionTiling P (extrudedRegion i start height X.arena \
                ((literalPrefixRegion i start cut X.physicalInput ∪ literalTailRegion i cut top A.region) ∪ ports)) ∧
              finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top (X.inner \ A.region)) := by
  obtain ⟨lower, upper, hL, hU, compile⟩ := hP.exists_positiveLiteralCohortConverter_threshold_four M hM
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  obtain ⟨D, _, fillExt⟩ := hQ.exists_positive_actualMixedCohortExterior
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M upper
  obtain ⟨minimum, _, fillCap⟩ := exists_uniform_actualAuxiliaryCap_primitiveCover M c d hcd upper hc hd hM
  let period : ℕ+ := ⟨(M : ℕ) * (D + 1), Nat.mul_pos M.pos (by omega)⟩
  have hPeriod : (M : ℕ) ∣ (period : ℕ) := dvd_mul_right _ _
  have hExtPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ) := by
    intro R hR j
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hR
    exact (hM B hB (i.succAbove j)).trans hPeriod
  have hD : D ≤ (period : ℕ) := by
    have hOne : 1 ≤ (M : ℕ) := M.pos
    exact (Nat.le_succ D).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (D + 1) hOne)
  obtain ⟨Ae, _, fillExt⟩ := fillExt period hExtPeriod hD
  let n := (period : ℕ) * (Ae + minimum + scaleFloor)
  let a := 1 + n
  have hOne : 1 ≤ (period : ℕ) := period.pos
  have hLen : Ae + minimum + scaleFloor ≤ n := by simpa only [one_mul] using Nat.mul_le_mul_right (Ae + minimum + scaleFloor) hOne
  have hAE : Ae ≤ a := by dsimp only [a]; omega
  have hAC : minimum ≤ a := by dsimp only [a]; omega
  have hDE : (period : ℕ) ∣ n := dvd_mul_right _ _
  refine ⟨lower, upper, a, hL, hU, by dsimp [a]; omega, by dsimp only [a]; omega,
    modEq_one_when_added_multiple _ _ (hPeriod.trans hDE), ?_⟩
  intro shellBound coreBound arrayBound
  obtain ⟨Ge, hGe, fillExt⟩ := fillExt a hAE (modEq_one_when_added_multiple _ _ hDE) shellBound
  obtain ⟨Gc, margin, bound, _, _, fillCap⟩ := fillCap a hAC coreBound arrayBound
  let fat := max Ge Gc
  refine ⟨fat, margin, bound, hGe.trans_le (le_max_left _ _), ?_⟩
  intro V E I _ _ _ g Lyt branch X chart hN₁ hN₂ hG root cap hConn start cut height clearance hClear
    hFront hRear hDiv core hInput hArena A
  have hG₁ : (Ge : ℤ) ≤ g := (Int.ofNat_le.mpr (le_max_left Ge Gc)).trans hG
  have hG₂ : (Gc : ℤ) ≤ g := (Int.ofNat_le.mpr (le_max_right Ge Gc)).trans hG
  have hg : 0 < g := (Int.ofNat_lt.mpr hGe).trans_le hG₁
  have hOuter : FiniteRegionTiling Q X.cells :=
    fillExt X hN₁ hG₁ root hConn (X.shell_projectedCharge_zero hP M i hM core hg hInput hArena)
  obtain ⟨cover⟩ := fillCap X chart hN₂ hG₂ root cap hConn i (cut - start).toNat clearance lower hClear core A
  have hInner := X.inner_eq_physicalInput_union_lowerCore
  let cover' := cover.castRegion (congrArg (fun Z => Z \ A.region) hInner)
  have hFit : X.physicalInput ∪ X.lowerCore ⊆ X.arena := by
    rw [← hInner, ← (X.partition hg).2]
    exact Finset.subset_union_right
  have hOut : A.region ⊆ X.physicalInput ∪ X.lowerCore :=
    A.region_subset_room.trans ((Lyt.roomCore_subset_innerNetwork cap).trans
      (Finset.subset_union_left.trans Finset.subset_union_right))
  have hOuter' : FiniteRegionTiling Q (X.arena \ (X.physicalInput ∪ X.lowerCore)) := by
    rw [← hInner, ← X.cells_eq_sdiff hg]
    exact hOuter
  obtain ⟨exports, hports, hDisj, hSub, hConcrete, hCharge⟩ :=
    compile i start cut height bound X.arena X.physicalInput X.lowerCore A.region core cover'
      hFront hRear hDiv hFit (X.physicalInput_disjoint_lowerCore hg) hOut hOuter'
  have hTail := congrArg (fun Z => literalTailRegion i cut (start + (height : ℤ)) (Z \ A.region)) hInner
  refine ⟨cover, exports, hports, hDisj, ?_, hConcrete, ?_⟩
  · intro u hu
    exact Eq.mpr (congrArg (fun F : Finset (Site 4) => u ∈ F) hTail) (hSub hu)
  · exact hCharge.trans (congrArg (finiteRegionCharge P) hTail.symm)

/-- The positive cohort converter with an explicit lower bound on the common scale. -/
theorem TwoAxisCondition.exists_uniform_positiveLiteralCohortConverter_of_actualChart_at_least {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (scaleFloor shellBound coreBound arrayBound : ℕ) :
    ∃ lower upper scale fat margin exportBound : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < scale ∧ scaleFloor ≤ scale ∧ 0 < fat ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {Lyt : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch Lyt}
        (X : ProtectedCohortExterior Lyt branch)
        (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window),
        Fintype.card X.Slot ≤ shellBound → Fintype.card (X.UpperSlot chart) ≤ coreBound → (fat : ℤ) ≤ g →
        ∀ (root cap : V), (∀ v, Relation.ReflTransGen Lyt.roomAdjacent root v) →
        ∀ (start cut : ℤ) (height clearance : ℕ), margin ≤ clearance →
          start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) → (M : ℕ) ∣ height →
          (core : CohortCoreCover M lower X.lowerCore) →
          finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) X.physicalInput = 0 →
          finiteRegionCharge (periodPalette M) X.arena = 0 →
          ∀ A : PhysicalCohortArrayPattern P M i X.physicalInput (Lyt.roomCore cap)
            scale clearance (cut - start).toNat arrayBound,
          ∃ cover : AuxiliaryBasePrimitiveCover M upper exportBound (X.inner \ A.region),
            ∃ exports : Fin cover.count → HalfOpenLatticeBox 4,
              let top := start + (height : ℤ)
              let ports := Finset.univ.biUnion fun t => (exports t).finsetCells
              (∀ t, let support := i.succAbove (cover.normal t)
                (exports t).lower support = (cover.box t).lower (cover.normal t) ∧
                (exports t).upper support = (cover.box t).upper (cover.normal t) ∧
                (exports t).upper i = top ∧
                ∀ j ≠ support, 0 < (exports t).upper j - (exports t).lower j ∧
                  (exports t).upper j - (exports t).lower j ≤ (upper : ℤ)) ∧
              Pairwise (fun t s => Disjoint (exports t).finsetCells (exports s).finsetCells) ∧
              ports ⊆ literalTailRegion i cut top (X.inner \ A.region) ∧
              FiniteRegionTiling P (extrudedRegion i start height X.arena \
                ((literalPrefixRegion i start cut X.physicalInput ∪ literalTailRegion i cut top A.region) ∪ ports)) ∧
              finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top (X.inner \ A.region)) := by
  obtain ⟨lower, upper, scale, hL, hU, hS, hFloor, hPhase, fill⟩ :=
    hP.exists_uniform_positiveLiteralCohortConverter_of_actualChart_scaleFirst M i hM scaleFloor
  obtain ⟨fat, margin, bound, hF, hFill⟩ := fill shellBound coreBound arrayBound
  exact ⟨lower, upper, scale, fat, margin, bound, hL, hU, hS, hFloor, hF, hPhase, hFill⟩

/-- The unrestricted scale variant of the positive literal cohort converter. -/
theorem TwoAxisCondition.exists_uniform_positiveLiteralCohortConverter_of_actualChart {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (shellBound coreBound arrayBound : ℕ) :
    ∃ lower upper scale fat margin exportBound : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < scale ∧ 0 < fat ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {Lyt : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch Lyt}
        (X : ProtectedCohortExterior Lyt branch)
        (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window),
        Fintype.card X.Slot ≤ shellBound → Fintype.card (X.UpperSlot chart) ≤ coreBound → (fat : ℤ) ≤ g →
        ∀ (root cap : V), (∀ v, Relation.ReflTransGen Lyt.roomAdjacent root v) →
        ∀ (start cut : ℤ) (height clearance : ℕ), margin ≤ clearance →
          start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) → (M : ℕ) ∣ height →
          (core : CohortCoreCover M lower X.lowerCore) →
          finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) X.physicalInput = 0 →
          finiteRegionCharge (periodPalette M) X.arena = 0 →
          ∀ A : PhysicalCohortArrayPattern P M i X.physicalInput (Lyt.roomCore cap)
            scale clearance (cut - start).toNat arrayBound,
          ∃ cover : AuxiliaryBasePrimitiveCover M upper exportBound (X.inner \ A.region),
            ∃ exports : Fin cover.count → HalfOpenLatticeBox 4,
              let top := start + (height : ℤ)
              let ports := Finset.univ.biUnion fun t => (exports t).finsetCells
              (∀ t, let support := i.succAbove (cover.normal t)
                (exports t).lower support = (cover.box t).lower (cover.normal t) ∧
                (exports t).upper support = (cover.box t).upper (cover.normal t) ∧
                (exports t).upper i = top ∧
                ∀ j ≠ support, 0 < (exports t).upper j - (exports t).lower j ∧
                  (exports t).upper j - (exports t).lower j ≤ (upper : ℤ)) ∧
              Pairwise (fun t s => Disjoint (exports t).finsetCells (exports s).finsetCells) ∧
              ports ⊆ literalTailRegion i cut top (X.inner \ A.region) ∧
              FiniteRegionTiling P (extrudedRegion i start height X.arena \
                ((literalPrefixRegion i start cut X.physicalInput ∪ literalTailRegion i cut top A.region) ∪ ports)) ∧
              finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top (X.inner \ A.region)) := by
  obtain ⟨lower, upper, scale, fat, margin, bound, hL, hU, hS, _, hF, hPhase, hFill⟩ :=
    hP.exists_uniform_positiveLiteralCohortConverter_of_actualChart_at_least M i hM 0
      shellBound coreBound arrayBound
  exact ⟨lower, upper, scale, fat, margin, bound, hL, hU, hS, hF, hPhase, hFill⟩

end ContinuousRectangleTilings

