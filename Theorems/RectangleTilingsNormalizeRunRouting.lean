import Theorems.RectangleTilingsRelativeRunRouting

/-!
# Encode actual whole-interval routes as normalized metadata

Reindexing preserves literal route weights and all interval balances.
Normalization translates the real run and owner list and removes the
source monomial from the actual edge weights.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def CommonIntervalOwnerRouting.reindex {nearFactor gap : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (e : W ≃ V) :
    CommonIntervalOwnerRouting F x P B i (fun D => owner (e D)) where
  weight D E := T.weight (e D) (e E)
  adjacent := fun D E => T.adjacent (e D) (e E)
  transverse := fun D E => T.transverse (e D) (e E)
  balance := by
    intro z hzlo hzhi D
    rw [e.sum_comp (fun E => T.weight E (e D)), e.sum_comp (fun E => T.weight (e D) E)]
    exact T.balance z hzlo hzhi (e D)

def CommonIntervalOwnerRouting.normalize {nearFactor gap M A window N n : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : Fin n → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hcount : n ≤ N) (hpositive : ∀ j, B.lower j < B.upper j) (hinjective : Function.Injective owner)
    (hweights : ∀ D E, T.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A)))
    (anchor : Site 4) (hbound : ∀ u ∈ runGeometryCells B, CoordinateDistLE window u anchor) :
    RelativeRunRouting P i M A window N where
  count := n
  count_le := hcount
  region := B.translate (-anchor)
  region_positive := by
    intro j
    change -anchor j+B.lower j < -anchor j+B.upper j
    have h := hpositive j
    omega
  region_bound := by
    intro u hu
    rw [runGeometryCells_translate_image] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have h := (coordinateDistLE_iff_sub_mem_cube v anchor).mp (hbound v hv)
    simpa only [show -anchor+v = v-anchor by abel] using h
  owner D := (owner D).translate (-anchor)
  owner_injective := by
    intro D E he
    exact hinjective (HalfOpenLatticeBox.translate_injective (-anchor) he)
  weight D E := chargeShift (deleteAxisPalette P i) (-Fin.removeNth i anchor) (T.weight D E)
  weights_mem := by
    intro D E
    exact hP.normalized_actual_run_weight_mem_catalogue i M A hMpos hM anchor (T.weight D E) (hweights D E) false

theorem CommonIntervalOwnerRouting.normalize_isRealized {nearFactor gap M A window N n : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : Fin n → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hcount : n ≤ N) (hpositive : ∀ j, B.lower j < B.upper j) (hinjective : Function.Injective owner)
    (hweights : ∀ D E, T.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A)))
    (anchor : Site 4) (hbound : ∀ u ∈ runGeometryCells B, CoordinateDistLE window u anchor)
    (hcover : actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i))) = Finset.univ.image owner) :
    (T.normalize hP hMpos hM hcount hpositive hinjective hweights anchor hbound).IsRealized F x anchor := by
  have hB : B = (B.translate (-anchor)).translate anchor := by
    rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]
  have ho : owner = (fun D => ((owner D).translate (-anchor)).translate anchor) := by
    funext D
    rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]
  refine ⟨T.congr_geometry hB ho, ?_, ?_⟩
  · intro D E
    rw [CommonIntervalOwnerRouting.congr_geometry_weight]
    change T.weight D E = chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor)
      (chargeShift (deleteAxisPalette P i) (-Fin.removeNth i anchor) (T.weight D E))
    rw [chargeShift_add, add_neg_cancel, chargeShift_zero]
  · change actualCarrierSlots F x
      ((runGeometryCells (literalSliceBox (B.translate (-anchor)) i ((B.translate (-anchor)).lower i))).image
        (fun u => anchor+u)) =
      Finset.univ.image (fun D => ((owner D).translate (-anchor)).translate anchor)
    have hs := literalSliceBox_translate B (-anchor) i (B.lower i)
    change literalSliceBox (B.translate (-anchor)) i ((B.translate (-anchor)).lower i) =
      (literalSliceBox B i (B.lower i)).translate (-anchor) at hs
    rw [hs, runGeometryCells_translate_image, siteImage_translate_add, add_neg_cancel]
    simp only [zero_add, Finset.image_id', HalfOpenLatticeBox.translate_add, add_neg_cancel,
      HalfOpenLatticeBox.translate_zero]
    exact hcover

theorem actual_owner_fin_enumeration {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (U : Finset (Site 4)) :
    ∃ e : Fin (actualCarrierSlots F x U).card ≃ ↥(actualCarrierSlots F x U),
      Function.Injective (fun D => (e D).val) ∧
      Finset.univ.image (fun D => (e D).val) = actualCarrierSlots F x U := by
  let e : Fin (actualCarrierSlots F x U).card ≃ ↥(actualCarrierSlots F x U) :=
    (Equiv.cast (congrArg (fun n => Fin n) (Fintype.card_coe (actualCarrierSlots F x U)).symm)).trans
      (Fintype.equivFin ↥(actualCarrierSlots F x U)).symm
  refine ⟨e, ?_, ?_⟩
  · intro D E he
    exact e.injective (Subtype.ext he)
  · ext D
    constructor
    · rintro h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact (e k).property
    · intro h
      exact Finset.mem_image.mpr ⟨e.symm ⟨D, h⟩, Finset.mem_univ _, by simp⟩

end ContinuousRectangleTilings
