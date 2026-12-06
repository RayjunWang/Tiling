import Theorems.RectangleTilingsChargeTranslationCatalogue
import Theorems.RectangleTilingsRelativePacketSelection

/-!
# Whole actual run routes in normalized finite metadata

The stored route has a literal bounded run, a complete injective owner
list and edge weights in a fixed translation-closed alphabet. Its
realization predicate identifies a real whole-interval route and the
complete actual bottom-slice owner set.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def CommonIntervalOwnerRouting.congr_geometry {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B B' : HalfOpenLatticeBox 4} {i : Fin 4} {owner owner' : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hB : B=B') (ho : owner=owner') :
    CommonIntervalOwnerRouting F x P B' i owner' := by
  cases hB
  cases ho
  exact T

theorem CommonIntervalOwnerRouting.congr_geometry_weight {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B B' : HalfOpenLatticeBox 4} {i : Fin 4} {owner owner' : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hB : B=B') (ho : owner=owner') (D E : V) :
    (T.congr_geometry hB ho).weight D E = T.weight D E := by
  cases hB
  cases ho
  rfl

structure RelativeRunRouting (P : Finset (Box 4)) (i : Fin 4) (M A window N : ℕ) where
  count : ℕ
  count_le : count ≤ N
  region : HalfOpenLatticeBox 4
  region_positive : ∀ j, region.lower j < region.upper j
  region_bound : ∀ u ∈ runGeometryCells region, u ∈ latticeCube 4 window
  owner : Fin count → HalfOpenLatticeBox 4
  owner_injective : Function.Injective owner
  weight : Fin count → Fin count → RectangleChargeRing (deleteAxisPalette P i)
  weights_mem : ∀ D E, weight D E ∈ normalizedActualRunWeightCatalogue P i M A

def RelativeRunRouting.bottom {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) : HalfOpenLatticeBox 4 :=
  literalSliceBox data.region i (data.region.lower i)

def RelativeRunRouting.IsRealized {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  ∃ T : CommonIntervalOwnerRouting F x P (data.region.translate anchor) i (fun D => (data.owner D).translate anchor),
    (∀ D E, T.weight D E = chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor) (data.weight D E)) ∧
    actualCarrierSlots F x ((runGeometryCells data.bottom).image (fun u => anchor+u)) =
      Finset.univ.image (fun D => (data.owner D).translate anchor)

theorem RelativeRunRouting.bottom_subset {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) : runGeometryCells data.bottom ⊆ runGeometryCells data.region := by
  intro u hu
  apply (mem_runGeometryCells _ _).mpr
  exact ((mem_literalSliceBox data.region i (data.region.lower i) ⟨le_rfl, data.region_positive i⟩ u).mp
    ((mem_runGeometryCells _ _).mp hu)).1

theorem RelativeRunRouting.isRealized_congr {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q) :
    data.IsRealized F x p ↔ data.IsRealized F y q := by
  have transport {x y : FreeBinaryShift 4} {p q : Site 4}
      (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q)
      (hreal : data.IsRealized F x p) : data.IsRealized F y q := by
    obtain ⟨T, hweight, hcover⟩ := hreal
    have hboxes : ∀ u ∈ runGeometryCells (data.region.translate p),
        F.boxAt y (q-p+u) = (F.boxAt x u).translate (q-p) := by
      intro u hu
      rw [runGeometryCells_translate_image] at hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      apply normalizedCoarseChartCode_site_transport F he
      intro j
      simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube v).mp (data.region_bound v hv) j
    have hproject : Fin.removeNth i (q-p)+Fin.removeNth i p = Fin.removeNth i q := by
      funext j
      change q (i.succAbove j)-p (i.succAbove j)+p (i.succAbove j) = q (i.succAbove j)
      omega
    have hroute : ∃ T' : CommonIntervalOwnerRouting F y P (data.region.translate q) i (fun D => (data.owner D).translate q),
        ∀ D E, T'.weight D E = chargeShift (deleteAxisPalette P i) (Fin.removeNth i q) (data.weight D E) := by
      have hB : (data.region.translate p).translate (q-p) = data.region.translate q := by
        rw [HalfOpenLatticeBox.translate_add, sub_add_cancel]
      have ho : (fun D => ((data.owner D).translate p).translate (q-p)) = (fun D => (data.owner D).translate q) := by
        funext D
        rw [HalfOpenLatticeBox.translate_add, sub_add_cancel]
      refine ⟨(T.transport y (q-p) hboxes).congr_geometry hB ho, ?_⟩
      intro D E
      rw [CommonIntervalOwnerRouting.congr_geometry_weight]
      change chargeShift _ _ (T.weight D E) = _
      rw [hweight, chargeShift_add, hproject]
    obtain ⟨T', hweight'⟩ := hroute
    refine ⟨T', hweight', ?_⟩
    have hbottom : ∀ u ∈ (runGeometryCells data.bottom).image (fun u => p+u),
        F.boxAt y (q-p+u) = (F.boxAt x u).translate (q-p) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      apply hboxes
      rw [runGeometryCells_translate_image]
      exact Finset.mem_image.mpr ⟨v, data.bottom_subset hv, rfl⟩
    have hs := actualCarrierSlots_transport F x y (q-p)
      ((runGeometryCells data.bottom).image (fun u => p+u)) hbottom
    rw [siteImage_translate_add, sub_add_cancel, hcover, Finset.image_image] at hs
    simpa only [Function.comp_def, HalfOpenLatticeBox.translate_add, sub_add_cancel] using hs
  exact ⟨transport he, transport he.symm⟩

def RelativeRunRouting.routing {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F x anchor) :
    CommonIntervalOwnerRouting F x P (data.region.translate anchor) i (fun D => (data.owner D).translate anchor) :=
  hreal.choose

theorem RelativeRunRouting.routing_weight {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F x anchor) (D E : Fin data.count) :
    (data.routing F x anchor hreal).weight D E =
      chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor) (data.weight D E) := hreal.choose_spec.1 D E

theorem RelativeRunRouting.routing_owner_cover {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F x anchor) :
    actualCarrierSlots F x ((runGeometryCells data.bottom).image (fun u => anchor+u)) =
      Finset.univ.image (fun D => (data.owner D).translate anchor) := hreal.choose_spec.2

theorem RelativeRunRouting.positive_packet_requests {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F x anchor)
    (hP : TwoAxisCondition P) (a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (D E : Fin data.count) (negative : Bool) (axes : Fin 3 ≃ Fin 3) (level : ℤ) :
    ∃ m ≤ normalizedActualRunPositivePacketBound P hP i M a A hMpos ha haM hM,
      ∀ origin gap start L hML, Nonempty (CenteredPositiveRunPacket P i axes M a hM
        (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level)
          (signedRunTransfer negative ((data.routing F x anchor hreal).weight D E))) origin gap start L hML m) := by
  have hc := signed_normalizedActualRunWeightCatalogue_mem P i M A (data.weights_mem D E) negative
  have h := normalizedActualRunPositivePacketBound_spec P hP i M a A hMpos ha haM hM axes _ hc anchor level
  have hs : signedRunTransfer negative ((data.routing F x anchor hreal).weight D E) =
      chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor) (signedRunTransfer negative (data.weight D E)) := by
    rw [data.routing_weight]
    cases negative <;> simp only [signedRunTransfer, Bool.false_eq_true, ↓reduceIte, map_neg]
  simpa only [← hs] using h

theorem exists_coherent_relative_run_routing_selection
    {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (Allowed : NormalizedCoarseChartCode 4 window (window+3*F.scale) → RelativeRunRouting P i M A window N → Prop)
    (hexists : ∀ x p, ∃ data, Allowed (normalizedCoarseChartCode F window x p) data ∧ data.IsRealized F x p) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → RelativeRunRouting P i M A window N,
      (∀ x p, Allowed (normalizedCoarseChartCode F window x p) (selected x p) ∧ (selected x p).IsRealized F x p) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g+p) = selected x p) ∧
      ∃ catalogue : Finset (RelativeRunRouting P i M A window N), ∀ x p, selected x p ∈ catalogue := by
  apply exists_coherent_relative_chart_selection F window
    (fun x p data => Allowed (normalizedCoarseChartCode F window x p) data ∧ data.IsRealized F x p) hexists
  intro x p y q he data
  rw [he]
  exact and_congr Iff.rfl (data.isRealized_congr F he)

def optionRelativeRunRoutingRealized {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4) :
    Option (RelativeRunRouting P i M A window N) → Prop
  | none => True
  | some data => data.IsRealized F x p

theorem exists_coherent_optional_relative_run_routing_selection
    {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (Allowed : NormalizedCoarseChartCode 4 window (window+3*F.scale) → Option (RelativeRunRouting P i M A window N) → Prop)
    (hexists : ∀ x p, ∃ data, Allowed (normalizedCoarseChartCode F window x p) data ∧ optionRelativeRunRoutingRealized F x p data) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → Option (RelativeRunRouting P i M A window N),
      (∀ x p, Allowed (normalizedCoarseChartCode F window x p) (selected x p) ∧ optionRelativeRunRoutingRealized F x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g+p) = selected x p) ∧
      ∃ catalogue : Finset (Option (RelativeRunRouting P i M A window N)), ∀ x p, selected x p ∈ catalogue := by
  apply exists_coherent_relative_chart_selection F window
    (fun x p data => Allowed (normalizedCoarseChartCode F window x p) data ∧ optionRelativeRunRoutingRealized F x p data) hexists
  intro x p y q he data
  rw [he]
  apply and_congr Iff.rfl
  cases data with
  | none => rfl
  | some data => exact data.isRealized_congr F he

end ContinuousRectangleTilings
