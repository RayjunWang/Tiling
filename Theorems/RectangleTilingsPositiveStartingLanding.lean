import Theorems.RectangleTilingsRestoredStartingLanding
import Theorems.RectangleTilingsProjectedOverlapOutlet
import Theorems.RectangleTilingsNativeFarDepth

/-! Actual positive projected outlet with the original starting collar restored. -/
set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

/-- Positively fill the connected native exterior and the separate
periodic part of the free-x wrapper. Only the two original-period
extension cores remain removed in that wrapper. -/
theorem TwoAxisCondition.exists_startingReceiver_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ (C : StartingColumnCollar) (domain sleeves : Finset (Site 3)) (R : HalfOpenLatticeBox 3)
        (A : ExteriorFatChart fat ((domain \ C.freeWrapper.finsetCells) ∪ sleeves))
        (freeWindow receiver : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      let ext := (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells
      let U := (domain \ C.freeWrapper.finsetCells) ∪ sleeves
      let V := (domain ∪ sleeves) \ ext
      C.extensionWidth 0 = C.extensionWidth 1 → (M : ℕ) ∣ C.extensionWidth 0 →
      (∀ k j, (periodicFat : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) →
      C.freeWrapper.finsetCells ⊆ domain → ext ⊆ C.freeWrapper.finsetCells →
      Disjoint domain sleeves → domain ⊆ R.finsetCells → sleeves ⊆ R.finsetCells →
      A.count ≤ N → freeWindow.IsNestedIn R →
      (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if reflected then freeWindow.lower i = R.lower i else freeWindow.upper i = R.upper i) →
      (∀ x ∈ freeWindow.finsetCells, (if reflected then x i = R.lower i else x i + 1 = R.upper i) → x ∈ U) →
      (∀ v, (if reflected then (A.cell v).lower i = R.lower i else (A.cell v).upper i = R.upper i) →
        ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper i - (A.cell v).lower i) →
      (∀ j ≠ i, (((A.count * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, receiver.lower j ≤ X.frame.frame.box.lower j ∧
          X.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (V ∪ X.output) ∧ finiteRegionCharge P X.output = -finiteRegionCharge P V := by
  obtain ⟨D, hD, solve⟩ := hP.exists_positiveProjectedOverlapOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve M hM hDM
  obtain ⟨periodicFat, periodicFill⟩ := StartingColumnCollar.exists_positiveFreeWrapperRemainder_three hP M hM
  refine ⟨minimum, periodicFat, hMin, fun a ha haM N => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha haM N
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hh C domain sleeves R A freeWindow receiver i reflected ext U V hSame hPeriod hWidth
    hW hCore hDisjoint hDom hSleeve hCount hNest hPos hFace hFree hDepth hOverlap
  have hUR : U ⊆ R.finsetCells := Finset.union_subset (Finset.sdiff_subset.trans hDom) hSleeve
  obtain ⟨X, hAxis, hReflected, hHeight, hWindow, hFill, _⟩ := solve gap height hg hh R A freeWindow receiver
    i reflected hCount hUR hNest hPos hFace hFree hDepth hOverlap
  have hFillW := periodicFill C hSame hPeriod hWidth
  have hDisjX : Disjoint R.finsetCells X.output := by
    apply Disjoint.mono_right X.output_subset_receivingBox
    exact R.disjoint_farLayerBox X.axis X.reflected X.height
  have hDS : Disjoint domain (sleeves ∪ X.output) :=
    Finset.disjoint_union_right.mpr ⟨hDisjoint, hDisjX.mono_left hDom⟩
  have hT : FiniteRegionTiling P ((domain \ C.freeWrapper.finsetCells) ∪ (sleeves ∪ X.output)) := by
    simpa only [U, Finset.union_assoc] using hFill
  have hCombined := C.restoreFreeWrapperRemainder domain (sleeves ∪ X.output) hDS hW hCore hT hFillW
  have hSep : Disjoint V X.output := hDisjX.mono_left
    (Finset.sdiff_subset.trans (Finset.union_subset hDom hSleeve))
  have hSepCore : Disjoint ext X.output := hDisjX.mono_left (hCore.trans (hW.trans hDom))
  have hEq : (domain ∪ (sleeves ∪ X.output)) \ ext = V ∪ X.output := by
    rw [← Finset.union_assoc, Finset.union_sdiff_distrib]
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr hSepCore.symm]
  have hFinal : FiniteRegionTiling P (V ∪ X.output) := by rw [← hEq]; exact hCombined
  have hCharge := finiteRegionCharge_union P V X.output hSep
  rw [hFinal.charge_eq_zero] at hCharge
  exact ⟨X, hAxis, hReflected, hHeight, hWindow, hFinal, by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hCharge.symm⟩

end ContinuousRectangleTilings
