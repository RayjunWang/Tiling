import Theorems.RectangleTilingsReparkedStreamCharge

/-! Exact charge neutrality of the two directed ports in a recoding slab. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- A recoding pair keeps the complete long interval. Moving the
complementary piece by the common period preserves the zero sum of
the literal pair in the full four-dimensional charge ring. -/
theorem TwoAxisCondition.periodicStreamPair_charge_zero_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (normal : Fin 4) (time : Fin 3) (B : HalfOpenLatticeBox 3) (cut : ℤ)
    (shift : Site 3) (start : ℤ) (length : ℕ) (hLength : M ∣ length)
    (hOrder : ∀ j, B.lower j ≤ B.upper j) (hCut : B.lower time ≤ cut ∧ cut ≤ B.upper time)
    (hPeriod : (M : ℤ) ∣ B.upper time - B.lower time) (hShift : ∀ j, (M : ℤ) ∣ shift j) :
    let incoming := extrudedRegion normal start length (clipBoxAtFace B time cut false).finsetCells
    let outgoing := extrudedRegion normal start length ((clipBoxAtFace B time cut true).translate shift).finsetCells
    finiteRegionCharge P incoming + finiteRegionCharge P outgoing = 0 := by
  intro incoming outgoing
  let Q := ContinuousRectangleTilings.deleteAxisPalette P normal
  have hSide (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ M := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (normal.succAbove j)
  have hDiv (R : Box 4) (hR : R ∈ P) : (R normal : ℕ) ∣ length := (hM R hR normal).trans hLength
  have hPair := (hP.deleteAxisPalette normal).periodicStreamPair_charge_zero_three M hSide B hOrder
    time cut hCut hPeriod shift hShift
  unfold incoming outgoing
  rw [← projectedExtrusionChargeMap_finiteRegion P normal start length hDiv,
    ← projectedExtrusionChargeMap_finiteRegion P normal start length hDiv, ← map_add, hPair, map_zero]

/-- The exact phase receiver can process both ends of a whole family of
recoding pairs. There is no balance premise relating different source
positions or normal supports. -/
theorem TwoAxisCondition.periodicStreamPairFamilies_charge_zero_four {P : Finset (Box 4)} {ι : Type*}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (I : Finset ι) (normal : ι → Fin 4) (time : ι → Fin 3) (B : ι → HalfOpenLatticeBox 3)
    (cut : ι → ℤ) (shift : ι → Site 3) (start : ι → ℤ) (length : ι → ℕ)
    (hLength : ∀ p ∈ I, M ∣ length p)
    (hOrder : ∀ p ∈ I, ∀ j, (B p).lower j ≤ (B p).upper j)
    (hCut : ∀ p ∈ I, (B p).lower (time p) ≤ cut p ∧ cut p ≤ (B p).upper (time p))
    (hPeriod : ∀ p ∈ I, (M : ℤ) ∣ (B p).upper (time p) - (B p).lower (time p))
    (hShift : ∀ p ∈ I, ∀ j, (M : ℤ) ∣ shift p j) :
    let input p := extrudedRegion (normal p) (start p) (length p)
      (clipBoxAtFace (B p) (time p) (cut p) false).finsetCells
    let output p := extrudedRegion (normal p) (start p) (length p)
      ((clipBoxAtFace (B p) (time p) (cut p) true).translate (shift p)).finsetCells
    ((I : Set ι).PairwiseDisjoint input) → ((I : Set ι).PairwiseDisjoint output) →
    Disjoint (I.biUnion input) (I.biUnion output) →
    finiteRegionCharge P (I.biUnion input ∪ I.biUnion output) = 0 := by
  intro input output hInput hOutput hBoth
  rw [finiteRegionCharge_union _ _ _ hBoth]
  have hEquation (U : ι → Finset (Site 4)) (hU : (I : Set ι).PairwiseDisjoint U) :
      finiteRegionCharge P (I.biUnion U) = ∑ p ∈ I, finiteRegionCharge P (U p) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hU
  rw [hEquation input hInput, hEquation output hOutput, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p hp
  exact hP.periodicStreamPair_charge_zero_four M hM (normal p) (time p) (B p) (cut p) (shift p)
    (start p) (length p) (hLength p hp) (hOrder p hp) (hCut p hp) (hPeriod p hp) (hShift p hp)

end ContinuousRectangleTilings

