import Theorems.RectangleTilingsPeriodicStreamPair
import Theorems.RectangleTilingsStreamPhaseBalance

/-! Exact charge conservation when streamed ports change their parking lane. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Moving a complete stream through a phase-matched relay preserves
its literal normal support. A common change of sign, as when reading
the complementary inside clips, also preserves a neutral union. -/
theorem finiteRegionCharge_reparkedStreamUnion_zero_four {P : Finset (Box 4)} {ι : Type*}
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (I : Finset ι) (axis : ι → Fin 4) (start : ι → ℤ) (length : ι → ℕ)
    (old new : ι → Finset (Site 3)) (sign : ℤ)
    (hLength : ∀ t ∈ I, M ∣ length t)
    (hOld : (I : Set ι).PairwiseDisjoint fun t => extrudedRegion (axis t) (start t) (length t) (old t))
    (hNew : (I : Set ι).PairwiseDisjoint fun t => extrudedRegion (axis t) (start t) (length t) (new t))
    (hCharge : ∀ t ∈ I, finiteRegionCharge (deleteAxisPalette P (axis t)) (new t) =
      sign • finiteRegionCharge (deleteAxisPalette P (axis t)) (old t))
    (hZero : finiteRegionCharge P (I.biUnion fun t => extrudedRegion (axis t) (start t) (length t) (old t)) = 0) :
    finiteRegionCharge P (I.biUnion fun t => extrudedRegion (axis t) (start t) (length t) (new t)) = 0 := by
  let box (F : ι → Finset (Site 3)) (t : ι) := extrudedRegion (axis t) (start t) (length t) (F t)
  have hSum (F : ι → Finset (Site 3)) (h : (I : Set ι).PairwiseDisjoint (box F)) :
      finiteRegionCharge P (I.biUnion (box F)) = ∑ t ∈ I, finiteRegionCharge P (box F t) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion h
  have hStep (t : ι) (ht : t ∈ I) : finiteRegionCharge P (box new t) = sign • finiteRegionCharge P (box old t) := by
    let i := axis t
    let s := start t
    let L := length t
    have hL (R : Box 4) (hR : R ∈ P) : (R i : ℕ) ∣ L := (hM R hR i).trans (hLength t ht)
    change finiteRegionCharge P (extrudedRegion i s L (new t)) =
      sign • finiteRegionCharge P (extrudedRegion i s L (old t))
    rw [← projectedExtrusionChargeMap_finiteRegion P i s L hL (new t),
      ← projectedExtrusionChargeMap_finiteRegion P i s L hL (old t), hCharge t ht, map_zsmul]
  change finiteRegionCharge P (I.biUnion (box old)) = 0 at hZero
  change finiteRegionCharge P (I.biUnion (box new)) = 0
  rw [hSum new hNew]
  calc
    _ = ∑ t ∈ I, sign • finiteRegionCharge P (box old t) := Finset.sum_congr rfl hStep
    _ = sign • (∑ t ∈ I, finiteRegionCharge P (box old t)) := Finset.smul_sum.symm
    _ = 0 := by rw [← hSum old hOld, hZero, smul_zero]

end ContinuousRectangleTilings

