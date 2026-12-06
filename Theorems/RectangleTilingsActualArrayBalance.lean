import Theorems.RectangleTilingsPhysicalArrayClosure
import Theorems.RectangleTilingsLiteralArrayStages

/-! Extract exact array balance directly from literal positive stages. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace PositiveArrayStage

/-- Read a positively compiled stage as exactly the input and output
array charges. This applies to the arbitrary-height outer cap as well
as the periodic bands. -/
theorem mapped_punctured_charge {a b : ArrayBoundary P movie scale}
    {physical channels : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (stage : PositiveArrayStage base a b (physical ∪ channels) start height)
    (M : ℕ+) (hD : Disjoint physical channels)
    (hPort : regionChargeToArrayLaurent P M movie (finiteRegionCharge P channels) = 0) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (extrudedRegion movie start height base \ physical)) =
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (a.below start)) +
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (b.above start height)) := by
  let full := extrudedRegion movie start height base
  let arr := a.below start ∪ b.above start height
  let raw := full \ physical
  let filled := full \ ((physical ∪ channels) ∪ arr)
  let compare := regionChargeToArrayLaurent P M movie
  have hArr : arr ⊆ full := Finset.union_subset (ArrayBoundary.below_subset stage.inputFits start)
    (ArrayBoundary.above_subset stage.outputFits start)
  have hPortIn : channels ∪ arr ⊆ raw := by
    intro u hu
    have hPD : Disjoint physical arr := (Finset.disjoint_union_left.mp stage.reserveDisjoint).1
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_sdiff.mpr ⟨stage.reserveSubset (Finset.mem_union_right _ h),
        fun hp => Finset.disjoint_left.mp hD hp h⟩
    · exact Finset.mem_sdiff.mpr ⟨hArr h, fun hp => Finset.disjoint_left.mp hPD hp h⟩
  have hRead : filled = raw \ (channels ∪ arr) := by
    change full \ ((physical ∪ channels) ∪ arr) = (full \ physical) \ (channels ∪ arr)
    rw [sdiff_sdiff, Finset.union_assoc]
    rfl
  have hPart : filled ∪ (channels ∪ arr) = raw := by
    rw [hRead, Finset.sdiff_union_of_subset hPortIn]
  have hFilled : Disjoint filled (channels ∪ arr) := by rw [hRead]; exact Finset.sdiff_disjoint
  have hDis : Disjoint channels arr := (Finset.disjoint_union_left.mp stage.reserveDisjoint).2
  have hTiled : finiteRegionCharge P filled = 0 := stage.positive.charge_eq_zero
  change compare (finiteRegionCharge P raw) =
    compare (finiteRegionCharge P (a.below start)) + compare (finiteRegionCharge P (b.above start height))
  rw [← hPart, finiteRegionCharge_union _ _ _ hFilled, hTiled, zero_add,
    finiteRegionCharge_union _ _ _ hDis, map_add, hPort, zero_add,
    finiteRegionCharge_union _ _ _ stage.boundaryDisjoint, map_add]

/-- A periodic stage's open array tails have the negative charge of
the original input prisms with the same placed carrier and height. -/
theorem mapped_above_eq_neg_below {A : ArrayBoundary P movie scale}
    (M : ℕ+) (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hHeight : (M : ℕ) ∣ height)
    (hFits : ∀ p ∈ A.carriers, A.height p ≤ height) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.above start height)) =
      -regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below start)) := by
  obtain ⟨hD, hT⟩ := arrayPrefix_tail_periodic A.carriers movie M scale height start A.atom hM hHeight hFits A.disjoint
  have h := congrArg (regionChargeToArrayLaurent P M movie) hT.charge_eq_zero
  rw [finiteRegionCharge_union _ _ _ hD, map_add, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Raw zero charge of an open periodic movie and its literal final cap
is exactly equality of the two placed array input charges. -/
theorem cap_balance_from_stages {A B : ArrayBoundary P movie scale}
    (M : ℕ+) (start capStart : ℤ) (height capHeight : ℕ)
    (physical capPhysical channels capChannels : Finset (Site 4))
    (openStage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) A
      (physical ∪ channels) start height)
    (capStage : PositiveArrayStage base B (ArrayBoundary.empty P movie scale)
      (capPhysical ∪ capChannels) capStart capHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hHeight : (M : ℕ) ∣ height)
    (hDis : Disjoint physical channels) (hCapDis : Disjoint capPhysical capChannels)
    (hPort : regionChargeToArrayLaurent P M movie (finiteRegionCharge P channels) = 0)
    (hCapPort : regionChargeToArrayLaurent P M movie (finiteRegionCharge P capChannels) = 0)
    (hZero : finiteRegionCharge P (extrudedRegion movie start height base \ physical) +
      finiteRegionCharge P (extrudedRegion movie capStart capHeight base \ capPhysical) = 0) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below start)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below capStart)) := by
  let compare := regionChargeToArrayLaurent P M movie
  have hA := openStage.mapped_punctured_charge M hDis hPort
  have hB := capStage.mapped_punctured_charge M hCapDis hCapPort
  have hE₁ : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.below, arrayInputPrefix, ArrayBoundary.empty]
  have hE₂ : (ArrayBoundary.empty P movie scale).above capStart capHeight = ∅ := by
    simp [ArrayBoundary.above, arrayOutputTail, ArrayBoundary.empty]
  have hEmpty : finiteRegionCharge P ∅ = 0 := by simp [finiteRegionCharge]
  rw [hE₁, hEmpty, map_zero, zero_add,
    mapped_above_eq_neg_below M start height hM hHeight (fun p hp => (openStage.outputFits p hp).1)] at hA
  rw [hE₂, hEmpty, map_zero, add_zero] at hB
  have h := congrArg compare hZero
  change compare (finiteRegionCharge P (extrudedRegion movie start height base \ physical) +
    finiteRegionCharge P (extrudedRegion movie capStart capHeight base \ capPhysical)) = compare 0 at h
  rw [map_add, hA, hB, map_zero] at h
  rw [add_comm, ← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h).symm

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

