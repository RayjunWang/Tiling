import Theorems.RectangleTilingsRunMetadataTransport

/-!
# Finite translation-orbit catalogues for normalized actual run weights

The projected charge quotient has a common coordinate period. Closing a
finite alphabet under the finitely many residue-vector translations
therefore absorbs arbitrary anchor normalization and physical face phase
correction without reference to a coarse scale.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def chargeResidueVector (M : ℕ) (phase : Fin 3 → Fin M) : Site 3 := fun i => ((phase i).val : ℤ)

def chargeTranslationCatalogue (P : Finset (Box 3)) (M : ℕ) (W : Finset (RectangleChargeRing P)) :
    Finset (RectangleChargeRing P) :=
  (Finset.univ : Finset (Fin 3 → Fin M)).biUnion (fun phase => W.image (chargeShift P (chargeResidueVector M phase)))

theorem TwoAxisCondition.chargeShift_eq_of_modEq_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (g h : Site 3) (hgh : ∀ i, Int.ModEq (M : ℤ) (g i) (h i)) (c : RectangleChargeRing P) :
    chargeShift P g c = chargeShift P h c := by
  change faceChargeMonomial P g*c = faceChargeMonomial P h*c
  rw [hP.faceChargeMonomial_eq_of_modEq_three M hM g h hgh]

theorem TwoAxisCondition.chargeShift_mem_translationCatalogue {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing P)) (g : Site 3) {c : RectangleChargeRing P} (hc : c ∈ W) :
    chargeShift P g c ∈ chargeTranslationCatalogue P M W := by
  have hMp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
  let phase (i : Fin 3) : Fin M := ⟨(g i % (M : ℤ)).toNat, by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg (g i) hMp.ne')
    have hlt := Int.emod_lt_of_pos (g i) hMp
    rw [← he] at hlt
    exact_mod_cast hlt⟩
  have hmod (i : Fin 3) : Int.ModEq (M : ℤ) (g i) (chargeResidueVector M phase i) := by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg (g i) hMp.ne')
    simpa only [phase, chargeResidueVector, he] using (Int.mod_modEq (g i) (M : ℤ)).symm
  apply Finset.mem_biUnion.mpr
  exact ⟨phase, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨c, hc, (hP.chargeShift_eq_of_modEq_three M hM g (chargeResidueVector M phase) hmod c).symm⟩⟩

theorem TwoAxisCondition.translationCatalogue_closed {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing P)) (g : Site 3) {c : RectangleChargeRing P}
    (hc : c ∈ chargeTranslationCatalogue P M W) :
    chargeShift P g c ∈ chargeTranslationCatalogue P M W := by
  obtain ⟨phase, _, hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
  rw [chargeShift_add]
  exact hP.chargeShift_mem_translationCatalogue M hMpos hM W _ hw

theorem TwoAxisCondition.subset_translationCatalogue {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (W : Finset (RectangleChargeRing P)) :
    W ⊆ chargeTranslationCatalogue P M W := by
  intro c hc
  simpa only [chargeShift_zero] using hP.chargeShift_mem_translationCatalogue M hMpos hM W 0 hc

theorem projectedAxisShift_eq_chargeShift (P : Finset (Box 3)) (i : Fin 3) (level : ℤ) (c : RectangleChargeRing P) :
    projectedAxisShift P i level c = chargeShift P (Pi.single i level) c := by
  change projectedAxisShift P i level c = faceChargeMonomial P (Pi.single i level)*c
  rw [faceChargeMonomial_axis]
  rfl

def normalizedActualRunWeightCatalogue (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ) :
    Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)) :=
  chargeTranslationCatalogue (ContinuousRectangleTilings.deleteAxisPalette P i) M (signedActualRunWeightCatalogue P i M A)

theorem projected_common_period {P : Finset (Box 4)} (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) :
    ∀ R ∈ ContinuousRectangleTilings.deleteAxisPalette P i, ∀ j : Fin 3, (R j : ℕ) ∣ M := by
  intro R hR j
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
  exact hM S hS (i.succAbove j)

theorem TwoAxisCondition.normalized_actual_run_weight_mem_catalogue {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (M A : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) (anchor : Site 4)
    (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i))
    (hc : c ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A))) (negative : Bool) :
    chargeShift (ContinuousRectangleTilings.deleteAxisPalette P i) (-Fin.removeNth i anchor) (signedRunTransfer negative c) ∈
      normalizedActualRunWeightCatalogue P i M A := by
  exact (hP.deleteAxisPalette i).chargeShift_mem_translationCatalogue M hMpos (projected_common_period i M hM)
    (signedActualRunWeightCatalogue P i M A) _ (signedRunTransfer_mem_catalogue P i M A c hc negative)

theorem TwoAxisCondition.normalized_run_catalogue_closed {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (M A : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) (g : Site 3)
    {c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)} (hc : c ∈ normalizedActualRunWeightCatalogue P i M A) :
    chargeShift (ContinuousRectangleTilings.deleteAxisPalette P i) g c ∈ normalizedActualRunWeightCatalogue P i M A :=
  (hP.deleteAxisPalette i).translationCatalogue_closed M hMpos (projected_common_period i M hM)
    (signedActualRunWeightCatalogue P i M A) g hc

theorem chargeTranslationCatalogue_card_le (P : Finset (Box 3)) (M : ℕ) (W : Finset (RectangleChargeRing P)) :
    (chargeTranslationCatalogue P M W).card ≤ M^3*W.card := by
  unfold chargeTranslationCatalogue
  calc
    _ ≤ ∑ phase : Fin 3 → Fin M, (W.image (chargeShift P (chargeResidueVector M phase))).card := Finset.card_biUnion_le
    _ ≤ ∑ _phase : Fin 3 → Fin M, W.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = _ := by simp

theorem signedActualRunWeightCatalogue_neg_closed (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ)
    {c : RectangleChargeRing (deleteAxisPalette P i)} (hc : c ∈ signedActualRunWeightCatalogue P i M A) :
    -c ∈ signedActualRunWeightCatalogue P i M A := by
  unfold signedActualRunWeightCatalogue at hc ⊢
  rcases Finset.mem_union.mp hc with hc | hc
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_union_left _ (by simpa only [neg_neg] using hw)

theorem normalizedActualRunWeightCatalogue_neg_closed (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ)
    {c : RectangleChargeRing (deleteAxisPalette P i)} (hc : c ∈ normalizedActualRunWeightCatalogue P i M A) :
    -c ∈ normalizedActualRunWeightCatalogue P i M A := by
  obtain ⟨phase, hphase, hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_biUnion.mpr ⟨phase, hphase, Finset.mem_image.mpr
    ⟨-w, signedActualRunWeightCatalogue_neg_closed P i M A hw, map_neg _ _⟩⟩

theorem signed_normalizedActualRunWeightCatalogue_mem (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ)
    {c : RectangleChargeRing (deleteAxisPalette P i)} (hc : c ∈ normalizedActualRunWeightCatalogue P i M A) (negative : Bool) :
    signedRunTransfer negative c ∈ normalizedActualRunWeightCatalogue P i M A := by
  cases negative with
  | false => exact hc
  | true => exact normalizedActualRunWeightCatalogue_neg_closed P i M A hc

def normalizedActualRunPositivePacketBound (P : Finset (Box 4)) (hP : TwoAxisCondition P)
    (i : Fin 4) (M a A : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) : ℕ :=
  (hP.uniform_centered_run_packet_bound i M a hMpos ha haM hM (normalizedActualRunWeightCatalogue P i M A)).choose

/-- The same finite packet bound handles every normalized anchor and
every physical face phase, before the lane origin or normal interval. -/
theorem normalizedActualRunPositivePacketBound_spec (P : Finset (Box 4)) (hP : TwoAxisCondition P)
    (i : Fin 4) (M a A : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) :
    ∀ axes : Fin 3 ≃ Fin 3, ∀ c ∈ normalizedActualRunWeightCatalogue P i M A, ∀ anchor : Site 4, ∀ level : ℤ,
      ∃ m ≤ normalizedActualRunPositivePacketBound P hP i M a A hMpos ha haM hM,
        ∀ origin gap start L hML, Nonempty (CenteredPositiveRunPacket P i axes M a hM
          (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level)
            (chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor) c)) origin gap start L hML m) := by
  intro axes c hc anchor level
  have hanchor := hP.normalized_run_catalogue_closed i M A hMpos hM (Fin.removeNth i anchor) hc
  have hphase : projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level)
      (chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor) c) ∈ normalizedActualRunWeightCatalogue P i M A := by
    rw [projectedAxisShift_eq_chargeShift]
    exact hP.normalized_run_catalogue_closed i M A hMpos hM _ hanchor
  exact (hP.uniform_centered_run_packet_bound i M a hMpos ha haM hM
    (normalizedActualRunWeightCatalogue P i M A)).choose_spec axes _ hphase

theorem CommonIntervalOwnerRouting.normalized_weights_mem_catalogue
    {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hP : TwoAxisCondition P) (M A : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hweights : ∀ D E, T.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A)))
    (anchor : Site 4) (negative : Bool) (D E : V) :
    chargeShift (deleteAxisPalette P i) (-Fin.removeNth i anchor) (signedRunTransfer negative (T.weight D E)) ∈
      normalizedActualRunWeightCatalogue P i M A :=
  hP.normalized_actual_run_weight_mem_catalogue i M A hMpos hM anchor (T.weight D E) (hweights D E) negative

/-- A literal real route therefore has phase-correct positive requests
from the new translation-closed bound. The `start` and `L` parameters are
the unchanged original run interval supplied to the packet generator. -/
theorem CommonIntervalOwnerRouting.normalized_positive_packet_requests
    {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hP : TwoAxisCondition P) (M a A : ℕ)
    (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hweights : ∀ D E, T.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A)))
    (anchor : Site 4) (negative : Bool) (D E : V) (axes : Fin 3 ≃ Fin 3) (level : ℤ) :
    ∃ m ≤ normalizedActualRunPositivePacketBound P hP i M a A hMpos ha haM hM,
      ∀ origin gap start L hML, Nonempty (CenteredPositiveRunPacket P i axes M a hM
        (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) (signedRunTransfer negative (T.weight D E)))
        origin gap start L hML m) := by
  have hc := T.normalized_weights_mem_catalogue hP M A hMpos hM hweights anchor negative D E
  have h := normalizedActualRunPositivePacketBound_spec P hP i M a A hMpos ha haM hM axes _ hc anchor level
  have hcancel : chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor)
      (chargeShift (deleteAxisPalette P i) (-Fin.removeNth i anchor) (signedRunTransfer negative (T.weight D E))) =
        signedRunTransfer negative (T.weight D E) := by
    rw [chargeShift_add, add_neg_cancel, chargeShift_zero]
  simpa only [hcancel] using h

theorem CommonIntervalOwnerRouting.transport_weights_mem_normalized_catalogue
    {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hP : TwoAxisCondition P) (M A : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hweights : ∀ D E, T.weight D E ∈ normalizedActualRunWeightCatalogue P i M A)
    (y : FreeBinaryShift 4) (g : Site 4)
    (hboxes : ∀ u ∈ runGeometryCells B, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    ∀ D E, (T.transport y g hboxes).weight D E ∈ normalizedActualRunWeightCatalogue P i M A := by
  intro D E
  exact hP.normalized_run_catalogue_closed i M A hMpos hM (Fin.removeNth i g) (hweights D E)

end ContinuousRectangleTilings

