import Theorems.RectangleTilingsJointAnchorClasses

/-!
# Finite interface loads from actual owner catalogues

Incoming owners are counted from the physical support of actual merged
carriers. Catalogue/slot/core-or-axis labels then give an explicit finite
bound for charge descriptions, including owners adjacent to the target.
This does not assert a positive routing or placement of those descriptions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def nearbyAssignedBoxes {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (A : ℕ) (center : Site d) : Finset (HalfOpenLatticeBox d) := by
  classical
  exact ((latticeCube d (A * F.scale)).image (fun delta => center + delta)).image (F.boxAt x)

theorem nearbyAssignedBoxes_mem {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center w : Site d) (hw : CoordinateDistLE (A * F.scale) w center) :
    F.boxAt x w ∈ nearbyAssignedBoxes F x A center := by
  classical
  exact Finset.mem_image.mpr ⟨w, Finset.mem_image.mpr ⟨w - center,
    (coordinateDistLE_iff_sub_mem_cube w center).mp hw, by abel⟩, rfl⟩

theorem nearbyAssignedBoxes_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ) (center : Site d) :
    (nearbyAssignedBoxes F x A center).card ≤ actualCoarseChartBound d A := by
  classical
  apply F.nearby_actual_boxes_card_le x A center
  intro C hC
  obtain ⟨w, hw, hwC⟩ := Finset.mem_image.mp hC
  obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨_, hwC, ?_⟩
  intro i
  simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube delta).mp hd i

theorem nearbyAssignedBoxes_lower_reference {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ) (center : Site d)
    {C : HalfOpenLatticeBox d} (hC : C ∈ nearbyAssignedBoxes F x A center) :
    F.boxAt x C.lower = C := by
  classical
  obtain ⟨w, _, hwC⟩ := Finset.mem_image.mp hC
  have hlow : C.lower ∈ (F.boxAt x w).cells := by
    intro i
    have hwide := (F.boxAt_width x w i).1
    rw [hwC] at hwide ⊢
    exact ⟨le_rfl, by have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _; omega⟩
  exact (F.boxAt_agrees_on_box x hlow).trans hwC

theorem actual_coarse_site_near_reference {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (owner : Site d)
    {z : Site d} (hz : z ∈ (F.boxAt x owner).cells) : CoordinateDistLE (3 * F.scale) z owner := by
  intro i
  have hzi := hz i
  have hoi := F.boxAt_contains x owner i
  have hwide := (F.boxAt_width x owner i).2
  rw [abs_le]
  change -(3 * (F.scale : ℤ)) ≤ z i - owner i ∧ z i - owner i ≤ 3 * (F.scale : ℤ)
  constructor <;> omega

/-- Every actual source lower corner of a merged carrier meeting a target
coarse owner is within five coarse scales of its reference site. -/
theorem incoming_carrier_owner_near {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (owner u : Site d) (B : MacroIndexBlock d)
    (hwidth : B.WidthAtMost 1) (hlow : B.lower = 0)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) {z : Site d}
    (hz : z ∈ (macroCarrierBox R phase (macroIndexBlockTranslate u B)).cells)
    (hzOwner : z ∈ (F.boxAt x owner).cells) :
    CoordinateDistLE (5 * F.scale) (periodicGridAnchor R phase u) owner := by
  have hwidth' : (macroIndexBlockTranslate u B).WidthAtMost 1 := by
    intro i
    have hi := hwidth i
    change u i + B.upper i - (u i + B.lower i) ≤ (1 : ℤ)
    omega
  have hlow' : (macroIndexBlockTranslate u B).lower = u := by
    change u + B.lower = u
    rw [hlow, add_zero]
  have hnear := macroCarrierBox_point_near_lower R phase hwidth' hmesh hz
  rw [hlow'] at hnear
  have ht := hnear.symm.triangle (actual_coarse_site_near_reference F x owner hzOwner)
  simpa only [show 2 * F.scale + 3 * F.scale = 5 * F.scale by omega] using ht

/-- Adjacent-owner contributions cannot escape the explicitly bounded
incoming chart. The catalogue carrier is used with its real owner domain. -/
theorem catalogue_source_owner_mem_incoming_chart {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (source target : Site d)
    (chart : Finset (HalfOpenLatticeBox d))
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (q : ↥(ownerRepresentativeLabels F x R phase reach margin (actualOwnerIndexDomain F x R phase source)
      (ownerIncidenceCuts chart R phase)))
    (t : Offset (ownerJointCatalogue F x R phase reach margin
      (actualOwnerIndexDomain F x R phase source) chart hexcl q).family.count)
    {z : Site d}
    (hz : z ∈ ((ownerJointCatalogue F x R phase reach margin
      (actualOwnerIndexDomain F x R phase source) chart hexcl q).family.copyBox t).cells)
    (hzTarget : z ∈ (F.boxAt x target).cells) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 target := by
  classical
  let T := ownerJointCatalogue F x R phase reach margin (actualOwnerIndexDomain F x R phase source) chart hexcl q
  let u := T.lower + offsetVector t
  have huS := T.index_mem t
  have huDomain := (Finset.mem_filter.mp huS).1
  have huOwner := (mem_actualOwnerIndexDomain F x R phase source u).mp huDomain
  have hlabel : F.boxAt x (periodicGridAnchor R phase u) = F.boxAt x source :=
    F.boxAt_agrees_on_box x huOwner
  have hzCarrier : z ∈ (macroCarrierBox R phase (macroIndexBlockTranslate u T.shape)).cells := by
    change z ∈ (T.family.copyBox t).cells at hz
    rw [T.copy_box t] at hz
    exact hz
  have hnear := incoming_carrier_owner_near F x R phase target u T.shape T.shape_width T.shape_lower
    hmesh hzCarrier hzTarget
  rw [← hlabel]
  exact nearbyAssignedBoxes_mem F x 5 target _ hnear

def localWitnessBoxes {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach : ℕ) (owner : Site d) :
    Finset (HalfOpenLatticeBox d) :=
  actualWitnessChart (F.boxAt x) R phase reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner))

abbrev LocalInterfaceLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (owner : Site d) :=
  ↥(ownerRepresentativeLabels F x R phase reach margin (actualOwnerIndexDomain F x R phase owner)
    (ownerIncidenceCuts (localWitnessBoxes F x R phase reach owner) R phase)) ×
      ↥(localWitnessBoxes F x R phase reach owner) × Fin (d + 1)

abbrev IncomingInterfaceLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d) :=
  Σ owner : ↥(nearbyAssignedBoxes F x 5 target),
    LocalInterfaceLabel F x R phase reach margin owner.val.lower

def interfaceCatalogueBound (d B : ℕ) : ℕ :=
  (12 * d * actualCoarseChartBound d (4 + B) + 1) ^ d *
    (4 * actualCoarseChartBound d (4 + B) + 1) ^ d

def localInterfaceLoadBound (d B : ℕ) : ℕ :=
  interfaceCatalogueBound d B * actualCoarseChartBound d (4 + B) * (d + 1)

def incomingInterfaceLoadBound (d B : ℕ) : ℕ :=
  actualCoarseChartBound d 5 * localInterfaceLoadBound d B

theorem localInterfaceLabel_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin B : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ B * F.scale) :
    Fintype.card (LocalInterfaceLabel F x R phase reach margin owner) ≤ localInterfaceLoadBound d B := by
  have hlabels := actual_owner_joint_catalogue_card_le F x R phase reach margin B owner hmesh hreach
  have hchart := F.actualWitnessChart_card_le x R phase reach 4 B
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) owner
    (actual_owner_profile_origins_near F x R phase owner hmesh) hreach
  simp only [LocalInterfaceLabel, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  change _ ≤ interfaceCatalogueBound d B * actualCoarseChartBound d (4 + B) * (d + 1)
  simpa only [interfaceCatalogueBound, Nat.mul_assoc] using
    Nat.mul_le_mul hlabels (Nat.mul_le_mul_right (d + 1) hchart)

theorem incomingInterfaceLabel_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin B : ℕ) (target : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ B * F.scale) :
    Fintype.card (IncomingInterfaceLabel F x R phase reach margin target) ≤ incomingInterfaceLoadBound d B := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _owner : ↥(nearbyAssignedBoxes F x 5 target), localInterfaceLoadBound d B := by
      apply Finset.sum_le_sum
      intro owner _
      exact localInterfaceLabel_card_le F x R phase reach margin B owner.val.lower hmesh hreach
    _ = (nearbyAssignedBoxes F x 5 target).card * localInterfaceLoadBound d B := by
      simp [Finset.sum_const]
    _ ≤ _ := Nat.mul_le_mul_right (localInterfaceLoadBound d B) (nearbyAssignedBoxes_card_le F x 5 target)

/-- Zero-charge descriptions may be discarded without increasing the
derived incoming load bound. In dimension four the five kinds are the
compact term and the four literal one-direction runs. -/
theorem nonzero_incoming_descriptions_card_le {d nearFactor gap : ℕ} {A : Type*} [Zero A] [DecidableEq A]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin B : ℕ) (target : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ B * F.scale)
    (charge : IncomingInterfaceLabel F x R phase reach margin target → A) :
    ((Finset.univ : Finset (IncomingInterfaceLabel F x R phase reach margin target)).filter
      (fun label => charge label ≠ 0)).card ≤ incomingInterfaceLoadBound d B := by
  classical
  exact (Finset.card_filter_le _ _).trans (by
    simpa only [Finset.card_univ] using incomingInterfaceLabel_card_le F x R phase reach margin B target hmesh hreach)

def optionalBoxCharge {d : ℕ} (palette : Finset (Box d)) (B : Option (HalfOpenLatticeBox d)) :
    RectangleChargeRing palette :=
  match B with
  | none => 0
  | some C => finiteRegionCharge palette (runGeometryCells C)

def coreRunBoxes (origin : Site 4) (r q : Fin 4 → ℕ) (M : ℕ) : Fin 5 → Option (HalfOpenLatticeBox 4) :=
  Fin.cases (some (runGeometryBox origin r))
    (fun i : Fin 4 => some (runGeometryRod origin r (fun j => M * q j) i))

theorem coreRunBoxes_subset (origin : Site 4) (r q : Fin 4 → ℕ) (M : ℕ)
    (kind : Fin 5) (B : HalfOpenLatticeBox 4) (hB : coreRunBoxes origin r q M kind = some B) :
    B.cells ⊆ (runGeometryBox origin (fun i => r i + M * q i)).cells := by
  cases kind using Fin.cases with
  | zero =>
      simp only [coreRunBoxes, Fin.cases_zero, Option.some.injEq] at hB
      rw [← hB]
      simpa only [runGeometryPiece_core] using
        runGeometryPiece_subset origin r (fun i => M * q i) (fun _ => false)
  | succ i =>
      simp only [coreRunBoxes, Fin.cases_succ, Option.some.injEq] at hB
      rw [← hB]
      simpa only [runGeometryPiece_single] using
        runGeometryPiece_subset origin r (fun j => M * q j) (runSingleVariant i)

structure CheckedSlotDescriptions (palette : Finset (Box 4)) (C : AlignedAnchorClass 4)
    (D : HalfOpenLatticeBox 4) (M base h0 : ℕ) where
  boxes : Fin 5 → Option (HalfOpenLatticeBox 4)
  charge_exact :
    (∑ t : Offset C.count, finiteRegionCharge palette
      (runGeometryCells (C.copyBox t) ∩ runGeometryCells D)) =
      ∑ kind : Fin 5, optionalBoxCharge palette (boxes kind)
  geometry : (∀ kind, boxes kind = none) ∨
    ∃ (origin : Site 4) (r q : Fin 4 → ℕ), boxes = coreRunBoxes origin r q M ∧
      ∀ i, h0 ≤ r i ∧ r i < base + M + h0 ∧ (q i = 0 ∨ h0 ≤ M * q i)
  slot_support : ∀ kind B, boxes kind = some B → B.cells ⊆ C.assembledBox.cells ∩ D.cells

/-- The five slot descriptions are derived from actual intersection
geometry and charge compression. This is a signed charge decomposition,
not a claim that independently compressed slots already form routed ports. -/
theorem exists_checked_slot_descriptions {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (C : AlignedAnchorClass 4) (D : HalfOpenLatticeBox 4)
    (hrefine : C.RefinesIncidence D) (M base h0 : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M) (hbase : h0 ≤ base)
    (hfat : ((C.copyBox C.zeroIndex).cells ∩ D.cells).Nonempty →
      ∀ i, (h0 : ℤ) ≤ C.intersectionUpper D i - C.intersectionOrigin D i) :
    Nonempty (CheckedSlotDescriptions palette C D M base h0) := by
  classical
  rcases C.actual_intersections_empty_or_uniform D hrefine with hempty | ⟨z, hzC, hzD, _⟩
  · refine ⟨{
      boxes := fun _ => none
      charge_exact := ?_
      geometry := Or.inl (fun _ => rfl)
      slot_support := by intro kind B hB; cases hB }⟩
    have heq (t : Offset C.count) : runGeometryCells (C.copyBox t) ∩ runGeometryCells D = ∅ := by
      ext w
      constructor
      · intro hw
        exfalso
        obtain ⟨hwC, hwD⟩ := Finset.mem_inter.mp hw
        exact Set.disjoint_left.mp (hempty t) ((mem_runGeometryCells _ _).mp hwC)
          ((mem_runGeometryCells _ _).mp hwD)
      · simp
    simp only [heq, finiteRegionCharge, Finset.sum_empty, Finset.sum_const_zero, optionalBoxCharge]
  · let E := C.intersectedClass D hrefine hzC hzD
    have hfatNat : ∀ i, h0 ≤ (E.fringe i : ℕ) := by
      intro i
      have hi := hfat ⟨z, hzC, hzD⟩ i
      change h0 ≤ (C.intersectionUpper D i - C.intersectionOrigin D i).toNat
      omega
    obtain ⟨r, q, hbounds, hbox, hcharge⟩ := hP.aligned_anchor_class_compression E
      M base h0 hMpos hM hbase hfatNat
    refine ⟨{
      boxes := coreRunBoxes E.origin r q M
      charge_exact := ?_
      geometry := Or.inr ⟨E.origin, r, q, rfl, hbounds⟩
      slot_support := ?_ }⟩
    · calc
        _ = finiteRegionCharge palette (runGeometryCells E.assembledBox) :=
          C.actual_intersections_charge_aggregate hrefine hzC hzD
        _ = ∑ t : Offset E.count, finiteRegionCharge palette (runGeometryCells (E.copyBox t)) :=
          E.finiteRegionCharge_eq_sum
        _ = _ := by
          rw [hcharge]
          conv_rhs => rw [Fin.sum_univ_succ]
          simp only [coreRunBoxes, Fin.cases_zero, Fin.cases_succ, optionalBoxCharge]
    · intro kind B hB w hw
      have hwWhole := coreRunBoxes_subset E.origin r q M kind B hB hw
      have hwE : w ∈ E.assembledBox.cells := Eq.mpr
        (congrArg (fun box : HalfOpenLatticeBox 4 => w ∈ box.cells) hbox) hwWhole
      obtain ⟨t, hwt, _⟩ := (E.partition w).mp hwE
      have hslot : w ∈ (C.copyBox t).cells ∩ D.cells := by
        change w ∈ ((C.intersectedClass D hrefine hzC hzD).copyBox t).cells at hwt
        rw [C.intersectedClass_copy_cells hrefine hzC hzD t] at hwt
        exact hwt
      exact ⟨C.copyBox_subset t hslot.1, hslot.2⟩

abbrev LocalClassIndex {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ) (owner : Site d) :=
  ↥(ownerRepresentativeLabels F x R phase reach margin (actualOwnerIndexDomain F x R phase owner)
    (ownerIncidenceCuts (localWitnessBoxes F x R phase reach owner) R phase))

abbrev localCatalogueFamily {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner) :=
  ownerJointCatalogue F x R phase reach margin (actualOwnerIndexDomain F x R phase owner)
    (localWitnessBoxes F x R phase reach owner) hexcl q

/-- The local slot fatness needed by the five-term description is derived
from actual completed carriers and actual coarse-box widths. -/
theorem actual_catalogue_slot_fat {nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (D : ↥(localWitnessBoxes F x R phase reach owner))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hmin : ∀ i, margin ≤ (R i : ℕ))
    (hreach : 3 * meshBound ≤ reach) (hgap : margin ≤ gap) :
    let C := (localCatalogueFamily F x R phase reach margin hexcl owner q).family
    ((C.copyBox C.zeroIndex).cells ∩ D.val.cells).Nonempty →
      ∀ i, (margin : ℤ) ≤ C.intersectionUpper D.val i - C.intersectionOrigin D.val i := by
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  let C := T.family
  change ((C.copyBox C.zeroIndex).cells ∩ D.val.cells).Nonempty → _
  rintro ⟨z, hzC, hzD⟩ i
  obtain ⟨s, hs⟩ := actualWitnessChart_real (F.boxAt x) R phase reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) D.property
  let u := T.lower + offsetVector C.zeroIndex
  have hwidth : (macroIndexBlockTranslate u T.shape).WidthAtMost 1 := by
    intro j
    have hj := T.shape_width j
    change u j + T.shape.upper j - (u j + T.shape.lower j) ≤ (1 : ℤ)
    omega
  have hzCarrier : z ∈ (macroCarrierBox R phase (macroIndexBlockTranslate u T.shape)).cells := by
    change z ∈ (T.family.copyBox C.zeroIndex).cells at hzC
    rw [T.copy_box C.zeroIndex] at hzC
    exact hzC
  have hcoarse : ∀ j, (margin : ℤ) ≤ (F.boxAt x s).upper j - (F.boxAt x s).lower j := by
    intro j
    have hwide := (F.boxAt_width x s j).1
    have hg : (margin : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hgap
    omega
  have hfat := macro_final_block_intersection_width (F.boxAt x)
    (fun _ _ hw => F.boxAt_agrees_on_box x hw) R phase (T.copy_class C.zeroIndex)
    hwidth hmesh hmin hreach hcoarse (by simpa only [hs] using hzD) hzCarrier i
  rw [← T.copy_box C.zeroIndex] at hfat
  change (margin : ℤ) ≤ min ((C.copyBox C.zeroIndex).upper i) ((F.boxAt x s).upper i) -
    max ((C.copyBox C.zeroIndex).lower i) ((F.boxAt x s).lower i) at hfat
  simpa only [AlignedAnchorClass.copyBox, runGeometryBox, AlignedAnchorClass.copyAnchor,
    AlignedAnchorClass.zeroIndex, Nat.cast_zero, zero_mul, add_zero, hs,
    AlignedAnchorClass.intersectionUpper, AlignedAnchorClass.intersectionOrigin] using hfat

theorem exists_actual_catalogue_slot_descriptions {nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (D : ↥(localWitnessBoxes F x R phase reach owner))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hmin : ∀ i, margin ≤ (R i : ℕ))
    (hreach : 3 * meshBound ≤ reach) (hgap : margin ≤ gap)
    (palette : Finset (Box 4)) (hP : TwoAxisCondition palette) (M base : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ palette, ∀ i : Fin 4, (A i : ℕ) ∣ M) (hbase : margin ≤ base) :
    Nonempty (CheckedSlotDescriptions palette
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family D.val M base margin) := by
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  exact exists_checked_slot_descriptions hP T.family D.val
    (T.family.refinesIncidence_of_chart T.refinement D.property) M base margin hMpos hM hbase
    (actual_catalogue_slot_fat F x R phase reach margin hexcl owner q D hmesh hmin hreach hgap)

def actualSlotDescription {nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (D : ↥(localWitnessBoxes F x R phase reach owner))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hmin : ∀ i, margin ≤ (R i : ℕ))
    (hreach : 3 * meshBound ≤ reach) (hgap : margin ≤ gap)
    (palette : Finset (Box 4)) (hP : TwoAxisCondition palette) (M base : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ palette, ∀ i : Fin 4, (A i : ℕ) ∣ M) (hbase : margin ≤ base) :
    CheckedSlotDescriptions palette
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family D.val M base margin :=
  Classical.choice (exists_actual_catalogue_slot_descriptions F x R phase reach margin hexcl owner q D
    hmesh hmin hreach hgap palette hP M base hMpos hM hbase)

/-- The derived slot boxes inherit actual source-owner support, so any
description meeting the target is represented in the incoming chart. -/
theorem actualSlotDescription_source_owner_mem {nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source target : Site 4) (q : LocalClassIndex F x R phase reach margin source)
    (D : ↥(localWitnessBoxes F x R phase reach source))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hmin : ∀ i, margin ≤ (R i : ℕ))
    (hreach : 3 * meshBound ≤ reach) (hgap : margin ≤ gap)
    (palette : Finset (Box 4)) (hP : TwoAxisCondition palette) (M base : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ palette, ∀ i : Fin 4, (A i : ℕ) ∣ M) (hbase : margin ≤ base)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (kind : Fin 5) (atom : HalfOpenLatticeBox 4)
    (hatom : (actualSlotDescription F x R phase reach margin hexcl source q D hmesh hmin hreach hgap
      palette hP M base hMpos hM hbase).boxes kind = some atom)
    {z : Site 4} (hzAtom : z ∈ atom.cells) (hzTarget : z ∈ (F.boxAt x target).cells) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 target := by
  let T := localCatalogueFamily F x R phase reach margin hexcl source q
  have hsupport := (actualSlotDescription F x R phase reach margin hexcl source q D hmesh hmin hreach hgap
    palette hP M base hMpos hM hbase).slot_support kind atom hatom hzAtom
  obtain ⟨t, hzt, _⟩ := (T.family.partition z).mp hsupport.1
  exact catalogue_source_owner_mem_incoming_chart F x R phase reach margin source target
    (localWitnessBoxes F x R phase reach source) hexcl hscale q t hzt hzTarget

def incomingActualAtomCharge {nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hmin : ∀ i, margin ≤ (R i : ℕ))
    (hreach : 3 * meshBound ≤ reach) (hgap : margin ≤ gap)
    (palette : Finset (Box 4)) (hP : TwoAxisCondition palette) (M base : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ palette, ∀ i : Fin 4, (A i : ℕ) ∣ M) (hbase : margin ≤ base) (target : Site 4)
    (label : IncomingInterfaceLabel F x R phase reach margin target) : RectangleChargeRing palette :=
  optionalBoxCharge palette ((actualSlotDescription F x R phase reach margin hexcl label.1.val.lower
    label.2.1 label.2.2.1 hmesh hmin hreach hgap palette hP M base hMpos hM hbase).boxes label.2.2.2)

def nonzeroDescriptions {ι : Type*} [Fintype ι] {A : Type*} [Zero A] (charge : ι → A) : Finset ι := by
  classical
  exact Finset.univ.filter (fun label => charge label ≠ 0)

/-- A concrete uniform bound on the derived nonzero compact/run slot
incidences, with actual geometry and actual charge values on every label. -/
theorem incoming_actual_atom_count_le {nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hmin : ∀ i, margin ≤ (R i : ℕ))
    (hreach : 3 * meshBound ≤ reach) (hgap : margin ≤ gap)
    (palette : Finset (Box 4)) (hP : TwoAxisCondition palette) (M base : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ palette, ∀ i : Fin 4, (A i : ℕ) ∣ M) (hbase : margin ≤ base) (target : Site 4)
    (B : ℕ) (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreachScale : reach ≤ B * F.scale) :
    (nonzeroDescriptions (incomingActualAtomCharge F x R phase reach margin hexcl hmesh hmin hreach hgap
      palette hP M base hMpos hM hbase target)).card ≤ incomingInterfaceLoadBound 4 B := by
  classical
  exact nonzero_incoming_descriptions_card_le F x R phase reach margin B target hscale hreachScale _

end ContinuousRectangleTilings
