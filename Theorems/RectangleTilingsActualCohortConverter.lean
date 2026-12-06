import Theorems.RectangleTilingsCohortCapFill
import Theorems.RectangleTilingsCohortCapPattern

/-! Positive literal cohort conversion from the actual geometric chart. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

private theorem modEq_one_of_dvd_add (d n : ℕ) (hd : d ∣ n) : Nat.ModEq d (1 + n) 1 := by
  change (1 + n) % d = 1 % d
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

/-- The actual protected chart and the selected physical output arrays
supply a positive converter. The projected shell and the auxiliary cap
are constructed by the routed D3 filler, then lifted and compiled
at the literal event. All extra omissions are actual final-face exports. -/
theorem TwoAxisCondition.exists_positiveLiteralCohortConverter_of_actualChart {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (shellBound coreBound arrayBound : ℕ) :
    ∃ lower upper scale fat margin : ℕ,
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
          ∃ bound, ∃ cover : AuxiliaryBasePrimitiveCover M upper bound (X.inner \ A.region),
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
  obtain ⟨De, _, fillExt⟩ := hQ.exists_positive_actualMixedCohortExterior
  obtain ⟨c, d, aux, hcd, _, _, hc, hd, _, _, hAux⟩ := exists_auxiliaryBarScales M upper
  let H := auxiliaryBarPalette M c d
  have hH : TwoAxisCondition H := auxiliaryBarPalette_twoAxisCondition M c d hcd
  obtain ⟨Dc, _, fillCap⟩ := hH.exists_positive_actualCohortCapFromMacroArrays
  let Me : ℕ+ := ⟨(M : ℕ) * (De + 1), Nat.mul_pos M.pos (by omega)⟩
  let Mc : ℕ+ := ⟨(aux : ℕ) * (Dc + 1), Nat.mul_pos aux.pos (by omega)⟩
  have hMe : (M : ℕ) ∣ (Me : ℕ) := dvd_mul_right _ _
  have hExtPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (Me : ℕ) := by
    intro R hR j
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hR
    exact (hM B hB (i.succAbove j)).trans hMe
  have hCapPeriod : ∀ R ∈ H, ∀ j, (R j : ℕ) ∣ (Mc : ℕ) :=
    fun R hR j => (hAux R hR j).1.trans (dvd_mul_right _ _)
  have hDe : De ≤ (Me : ℕ) := by
    have hOne : 1 ≤ (M : ℕ) := M.pos
    exact (Nat.le_succ De).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (De + 1) hOne)
  have hDc : Dc ≤ (Mc : ℕ) := by
    have hOne : 1 ≤ (aux : ℕ) := aux.pos
    exact (Nat.le_succ Dc).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (Dc + 1) hOne)
  obtain ⟨Ae, _, fillExt⟩ := fillExt Me hExtPeriod hDe
  obtain ⟨Ac, _, fillCap⟩ := fillCap Mc hCapPeriod hDc
  let n := (Me : ℕ) * (Mc : ℕ) * (Ae + Ac)
  let a := 1 + n
  have hOne : 1 ≤ (Me : ℕ) * (Mc : ℕ) := Nat.mul_pos Me.pos Mc.pos
  have hLen : Ae + Ac ≤ n := by simpa only [one_mul] using Nat.mul_le_mul_right (Ae + Ac) hOne
  have hAE : Ae ≤ a := by dsimp only [a]; omega
  have hAC : Ac ≤ a := by dsimp only [a]; omega
  have hDE : (Me : ℕ) ∣ n := (dvd_mul_right (Me : ℕ) _).trans (dvd_mul_right _ _)
  have hDC : (Mc : ℕ) ∣ n := (dvd_mul_left (Mc : ℕ) _).trans (dvd_mul_right _ _)
  obtain ⟨Ge, hGe, fillExt⟩ := fillExt a hAE (modEq_one_of_dvd_add _ _ hDE) shellBound
  obtain ⟨Gc, margin, _, fillCap⟩ := fillCap a hAC (modEq_one_of_dvd_add _ _ hDC) M coreBound arrayBound
  let fat := max Ge Gc
  refine ⟨lower, upper, a, fat, margin, hL, hU, by dsimp [a]; omega,
    hGe.trans_le (le_max_left _ _), modEq_one_of_dvd_add _ _ (hMe.trans hDE), ?_⟩
  intro V E I _ _ _ g Lyt branch X chart hN₁ hN₂ hG root cap hConn start cut height clearance hClear
    hFront hRear hDiv core hInput hArena A
  have hG₁ : (Ge : ℤ) ≤ g := (Int.ofNat_le.mpr (le_max_left Ge Gc)).trans hG
  have hG₂ : (Gc : ℤ) ≤ g := (Int.ofNat_le.mpr (le_max_right Ge Gc)).trans hG
  have hg : 0 < g := (Int.ofNat_lt.mpr hGe).trans_le hG₁
  have hOuter : FiniteRegionTiling Q X.cells :=
    fillExt X hN₁ hG₁ root hConn (X.shell_projectedCharge_zero hP M i hM core hg hInput hArena)
  have hCap : FiniteRegionTiling H (X.inner \ A.region) :=
    fillCap X chart hN₂ hG₂ root cap hConn i (cut - start).toNat clearance hM hClear A
      (X.upper_auxiliaryCharge_zero hg cap A core c d hcd)
  obtain ⟨bound, ⟨cover⟩⟩ := AuxiliaryBasePrimitiveCover.exists_ofAuxiliaryTiling M c d upper hc hd _ hCap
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
  refine ⟨bound, cover, exports, hports, hDisj, ?_, hConcrete, ?_⟩
  · intro u hu
    exact Eq.mpr (congrArg (fun F : Finset (Site 4) => u ∈ F) hTail) (hSub hu)
  · exact hCharge.trans (congrArg (finiteRegionCharge P) hTail.symm)

end ContinuousRectangleTilings

