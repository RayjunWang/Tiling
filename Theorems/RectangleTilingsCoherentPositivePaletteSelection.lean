import Theorems.RectangleTilingsActualPaletteResidualBalance

/-!
# Coherent selection of positive palette certificates

Matching finite actual charts preserve both normalized endpoint incidence
and the entire normalized owner vector of every bounded relative region.
Thus pointwise physical positive certificates can be selected continuously
and equivariantly, without an assumed validity-congruence premise.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

structure RelativePositiveRegion (P : Finset (Box 4)) (window : ℕ) where
  region : Finset (Site 4)
  bound : ∀ z ∈ region, z ∈ latticeCube 4 window
  tiling : FiniteRegionTiling P region

def RelativePositiveRegion.atAnchor {P : Finset (Box 4)} {window : ℕ}
    (U : RelativePositiveRegion P window) (anchor : Site 4) : Finset (Site 4) :=
  U.region.image (fun z => anchor + z)

def RelativePositiveRegion.normalizedVector {nearFactor gap window : ℕ}
    {P : Finset (Box 4)} (U : RelativePositiveRegion P window)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    (relativeOwner : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  normalizedActualCarrierVector F x P anchor (U.atAnchor anchor) (relativeOwner.translate anchor)

theorem RelativePositiveRegion.atAnchor_tiling {P : Finset (Box 4)} {window : ℕ}
    (U : RelativePositiveRegion P window) (anchor : Site 4) :
    FiniteRegionTiling P (U.atAnchor anchor) := U.tiling.translate_image anchor

/-- Normalize a genuinely constructed physical positive packet. -/
def ActualProtectedPositivePacket.normalizeRegion
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind) :
    RelativePositiveRegion P (R * F.scale) where
  region := T.region.image (fun z => -anchor + z)
  bound z hz := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hw
    have hn := T.near k w (((T.packet.box k).mem_finsetCells_iff w).mp hk)
    apply (mem_latticeCube (-anchor + w)).mpr
    intro i
    simpa only [Pi.add_apply, Pi.neg_apply, neg_add_eq_sub] using hn i
  tiling := T.packet.tiling.translate_image (-anchor)

theorem ActualProtectedPositivePacket.normalizeRegion_atAnchor
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind) :
    T.normalizeRegion.atAnchor anchor = T.region := by
  change (T.region.image (fun z => -anchor + z)).image (fun z => anchor + z) = T.region
  rw [siteImage_translate_add, add_neg_cancel]
  simp only [zero_add, Finset.image_id']

theorem ActualProtectedPositivePacket.normalized_center_realized
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind) (i : Fin 4) :
    anchor i + (T.center - anchor) i ∈ actualEndpointLevels F x A anchor i := by
  have he : anchor i + (T.center - anchor) i = T.center i := by simp only [Pi.sub_apply]; omega
  rw [he]
  exact T.levels i

theorem RelativePositiveRegion.normalizedVector_congr {nearFactor gap window L : ℕ}
    {P : Finset (Box 4)} (U : RelativePositiveRegion P window)
    (F : RegulatedFaceFamily 4 nearFactor gap) {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hwindow : window ≤ L) (D : HalfOpenLatticeBox 4) :
    U.normalizedVector F x p D = U.normalizedVector F y q D := by
  have hU : ∀ z ∈ U.atAnchor p, CoordinateDistLE L z p := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    intro i
    have hb := (mem_latticeCube w).mp (U.bound w hw) i
    have hl : (window : ℤ) ≤ L := by exact_mod_cast hwindow
    simpa only [Pi.add_apply, add_sub_cancel_left] using hb.trans hl
  have h := normalizedActualCarrierVector_transport F he P (U.atAnchor p) (D.translate p) hU
  have hregion : (U.atAnchor p).image (fun z => q - p + z) = U.atAnchor q := by
    unfold RelativePositiveRegion.atAnchor
    rw [siteImage_translate_add, sub_add_cancel]
  have howner : (D.translate p).translate (q - p) = D.translate q := by
    rw [HalfOpenLatticeBox.translate_add, sub_add_cancel]
  rw [hregion, howner] at h
  exact h.symm

theorem actual_normalized_endpoint_membership_congr {d nearFactor gap A L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hL : A * F.scale ≤ L) (center : Site d) (i : Fin d) :
    p i + center i ∈ actualEndpointLevels F x A p i ↔
      q i + center i ∈ actualEndpointLevels F y A q i := by
  have transport {x y : FreeBinaryShift d} {p q : Site d}
      (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
      (h : p i + center i ∈ actualEndpointLevels F x A p i) :
      q i + center i ∈ actualEndpointLevels F y A q i := by
    obtain ⟨B, hB, hlevel⟩ := (mem_actualEndpointLevels F x A p i _).mp h
    have hb := nearbyAssignedBoxes_transport F he hL
    have hBm : B.translate (q - p) ∈ nearbyAssignedBoxes F y A q := by
      rw [hb]
      exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
    apply (mem_actualEndpointLevels F y A q i _).mpr
    refine ⟨_, hBm, ?_⟩
    rcases hlevel with hlevel | hlevel
    · left
      change q i + center i = (q - p) i + B.lower i
      simp only [Pi.sub_apply]
      omega
    · right
      change q i + center i = (q - p) i + B.upper i
      simp only [Pi.sub_apply]
      omega
  exact ⟨transport he, transport he.symm⟩

/-- Pure certificate data may retain component, axis, both edge slots,
literal correction intervals, private index and all original tiling data.
The actual endpoint and charge conditions below have proved chart congruence. -/
theorem exists_coherent_positive_palette_selection
    {nearFactor gap A window L : ℕ} {P : Finset (Box 4)}
    {Key Y : Type*} [Finite Key]
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (key : FreeBinaryShift 4 → Site 4 → Key)
    (hlocal : ∀ p, IsLocallyConstant (fun x => key x p))
    (hshift : ∀ g x p, key (shiftFree g x) (g + p) = key x p)
    (region : Y → RelativePositiveRegion P window) (center : Y → Site 4)
    (Allowed : Key → Y → Prop) (target : Key → HalfOpenLatticeBox 4 → RectangleChargeRing P)
    (hwindow : window ≤ L) (hA : A * F.scale ≤ L)
    (hexists : ∀ x p, ∃ certificate : Y,
      Allowed (key x p) certificate ∧
      (∀ i, p i + center certificate i ∈ actualEndpointLevels F x A p i) ∧
      ∀ D, (region certificate).normalizedVector F x p D = target (key x p) D) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → Y,
      (∀ x p, Allowed (key x p) (selected x p) ∧
        (∀ i, p i + center (selected x p) i ∈ actualEndpointLevels F x A p i) ∧
        ∀ D, (region (selected x p)).normalizedVector F x p D = target (key x p) D) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g + p) = selected x p) ∧
      ∃ catalogue : Finset Y, ∀ x p, selected x p ∈ catalogue := by
  let jointKey := fun x p => (normalizedCoarseChartCode F L x p, key x p)
  have hJointLocal (p : Site 4) : IsLocallyConstant (fun x => jointKey x p) :=
    (normalizedCoarseChartCode_isLocallyConstant F L p).prodMk (hlocal p)
  have hJointShift (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
      jointKey (shiftFree g x) (g + p) = jointKey x p := by
    simp only [jointKey, normalizedCoarseChartCode_translate, hshift]
  let Valid := fun x p certificate => Allowed (key x p) certificate ∧
    (∀ i, p i + center certificate i ∈ actualEndpointLevels F x A p i) ∧
    ∀ D, (region certificate).normalizedVector F x p D = target (key x p) D
  apply exists_coherent_finite_key_selection jointKey hJointLocal hJointShift Valid hexists
  intro x p y q he certificate
  have hc := congrArg Prod.fst he
  have hk := congrArg Prod.snd he
  change normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q at hc
  change key x p = key y q at hk
  dsimp only [Valid]
  rw [hk]
  apply and_congr Iff.rfl
  apply and_congr
  · exact forall_congr' (fun i => actual_normalized_endpoint_membership_congr F hc hA (center certificate) i)
  · exact forall_congr' (fun D => by rw [(region certificate).normalizedVector_congr F hc hwindow D])

end ContinuousRectangleTilings
