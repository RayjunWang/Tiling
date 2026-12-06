import Theorems.RectangleTilingsUniformActualCohortConverter
import Theorems.RectangleTilingsConstructedCollaredCap

/-! A common literal array scale for the cohort movie and the final cap. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def LiteralCohortConverterAtScale (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (lower upper scale : ℕ) : Prop :=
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
              finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top (X.inner \ A.region))

/-- Both the exact capped array inventory and the actual cohort converter
use the same chosen scale. The scale can also exceed a prescribed upward
update threshold and is selected before geometric counts. -/
theorem TwoAxisCondition.exists_sharedCohortCapScale_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (scaleFloor : ℕ) :
    ∃ minimum capHeight lower upper scale : ℕ,
      0 < minimum ∧ 0 < capHeight ∧ 0 < lower ∧ 0 < upper ∧ 0 < scale ∧
      scaleFloor ≤ scale ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ConstructedCollaredOuterCapAtScale P M movie minimum capHeight scale ∧
      LiteralCohortConverterAtScale P M movie lower upper scale := by
  obtain ⟨minimum, capHeight, capFloor, hMinimum, hCapHeight, cap⟩ :=
    hP.exists_constructedCollaredOuterCapAtScale_four M hM movie
  obtain ⟨lower, upper, scale, hLower, hUpper, hScale, hFloor, hPhase, cohort⟩ :=
    hP.exists_uniform_positiveLiteralCohortConverter_of_actualChart_scaleFirst M movie hM (max capFloor scaleFloor)
  exact ⟨minimum, capHeight, lower, upper, scale, hMinimum, hCapHeight, hLower, hUpper, hScale,
    (le_max_right _ _).trans hFloor, hPhase, cap scale ((le_max_left _ _).trans hFloor) hPhase, cohort⟩

end ContinuousRectangleTilings
