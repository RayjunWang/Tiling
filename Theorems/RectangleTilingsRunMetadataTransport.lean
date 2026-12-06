import Theorems.RectangleTilingsRunRequestTransport
import Theorems.RectangleTilingsActualAlignedFiberTransport

/-!
# Literal charge and routing metadata under physical transport

Physical charges transform by translation monomials. Normalizing at the
real source anchor makes the complete actual owner-fragment vector
invariant, including its literal support.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def chargeShift {d : ℕ} (P : Finset (Box d)) (g : Site d) : RectangleChargeRing P →+ RectangleChargeRing P where
  toFun c := Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) * c
  map_zero' := mul_zero _
  map_add' := mul_add _

theorem chargeShift_add {d : ℕ} (P : Finset (Box d)) (g h : Site d) (c : RectangleChargeRing P) :
    chargeShift P g (chargeShift P h c) = chargeShift P (g+h) c := by
  change _ * (_ * c) = _ * c
  rw [latticeMonomial_add, map_mul, mul_assoc]

theorem chargeShift_zero {d : ℕ} (P : Finset (Box d)) (c : RectangleChargeRing P) : chargeShift P 0 c = c := by
  have hz : latticeMonomial (0 : Site d) = 1 := map_one (AddMonoidAlgebra.of ℤ (Site d))
  change Ideal.Quotient.mk _ (latticeMonomial 0) * c = c
  rw [hz, map_one, one_mul]

theorem chargeShift_cancel {d : ℕ} (P : Finset (Box d)) (g : Site d) (c : RectangleChargeRing P) :
    chargeShift P (-g) (chargeShift P g c) = c := by
  rw [chargeShift_add, neg_add_cancel, chargeShift_zero]

theorem chargeShift_injective {d : ℕ} (P : Finset (Box d)) (g : Site d) : Function.Injective (chargeShift P g) := by
  intro a b he
  have h := congrArg (chargeShift P (-g)) he
  simpa only [chargeShift_cancel] using h

theorem HalfOpenLatticeBox.translate_injective {d : ℕ} (g : Site d) :
    Function.Injective (fun B : HalfOpenLatticeBox d => B.translate g) := by
  intro B C he
  have h := congrArg (fun B : HalfOpenLatticeBox d => B.translate (-g)) he
  simpa only [HalfOpenLatticeBox.translate_neg_cancel] using h

theorem actualCarrierFragment_transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (g : Site d)
    (U : Finset (Site d)) (D : HalfOpenLatticeBox d)
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    actualCarrierFragment F y (U.image (fun u => g+u)) (D.translate g) =
      (actualCarrierFragment F x U D).image (fun u => g+u) := by
  ext z
  simp only [actualCarrierFragment, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, howner⟩
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    apply HalfOpenLatticeBox.translate_injective g
    exact (hboxes u hu).symm.trans howner
  · rintro ⟨u, ⟨hu, howner⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, (hboxes u hu).trans (congrArg (fun B => B.translate g) howner)⟩

theorem actualCarrierVector_transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (P : Finset (Box d)) (g : Site d)
    (U : Finset (Site d)) (D : HalfOpenLatticeBox d)
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    actualCarrierVector F y P (U.image (fun u => g+u)) (D.translate g) =
      chargeShift P g (actualCarrierVector F x P U D) := by
  unfold actualCarrierVector
  rw [actualCarrierFragment_transport F x y g U D hboxes, finiteRegionCharge_translate_image]
  rfl

theorem actualCarrierSlots_transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (g : Site d) (U : Finset (Site d))
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    actualCarrierSlots F y (U.image (fun u => g+u)) =
      (actualCarrierSlots F x U).image (fun D => D.translate g) := by
  simp only [actualCarrierSlots, Finset.image_image]
  apply Finset.image_congr
  intro u hu
  exact hboxes u hu

def normalizedActualCarrierVector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (anchor : Site d) (U : Finset (Site d)) (D : HalfOpenLatticeBox d) : RectangleChargeRing P :=
  chargeShift P (-anchor) (actualCarrierVector F x P U D)

theorem normalizedActualCarrierVector_transport {d nearFactor gap L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (P : Finset (Box d)) (U : Finset (Site d)) (D : HalfOpenLatticeBox d)
    (hU : ∀ u ∈ U, CoordinateDistLE L u p) :
    normalizedActualCarrierVector F y P q (U.image (fun u => q-p+u)) (D.translate (q-p)) =
      normalizedActualCarrierVector F x P p U D := by
  unfold normalizedActualCarrierVector
  rw [actualCarrierVector_transport F x y P (q-p) U D
    (fun u hu => normalizedCoarseChartCode_site_transport F he (hU u hu)), chargeShift_add,
    show -q+(q-p) = -p by abel]

theorem projectedRegionSlice_translate_image (i : Fin 4) (z : ℤ) (U : Finset (Site 4)) (g : Site 4) :
    projectedRegionSlice i (g i+z) (U.image (fun u => g+u)) =
      (projectedRegionSlice i z U).image (fun v => Fin.removeNth i g + v) := by
  unfold projectedRegionSlice
  rw [Finset.filter_image]
  simp only [Pi.add_apply, add_right_inj]
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro u _
  rfl

theorem actualProjectedSliceCharge_transport {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x y : FreeBinaryShift 4) (P : Finset (Box 4))
    (g : Site 4) (U : Finset (Site 4)) (D : HalfOpenLatticeBox 4) (i : Fin 4) (z : ℤ)
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    finiteRegionCharge (deleteAxisPalette P i)
      (projectedRegionSlice i (g i+z) (actualCarrierFragment F y (U.image (fun u => g+u)) (D.translate g))) =
      chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)
        (finiteRegionCharge (deleteAxisPalette P i) (projectedRegionSlice i z (actualCarrierFragment F x U D))) := by
  rw [actualCarrierFragment_transport F x y g U D hboxes, projectedRegionSlice_translate_image,
    finiteRegionCharge_translate_image]
  rfl

theorem LatticeUnitAdjacent.translate {d : ℕ} {u v : Site d} (h : LatticeUnitAdjacent u v) (g : Site d) :
    LatticeUnitAdjacent (g+u) (g+v) := by
  obtain ⟨i, hi, hrest⟩ := h
  refine ⟨i, ?_, fun j hj => by simp only [Pi.add_apply, hrest j hj]⟩
  simp only [Pi.add_apply]
  omega

theorem ActualCarrierOwnersAdjacent.transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (g : Site d)
    (U : Finset (Site d)) (D E : HalfOpenLatticeBox d)
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g)
    (hadj : ActualCarrierOwnersAdjacent F x U D E) :
    ActualCarrierOwnersAdjacent F y (U.image (fun u => g+u)) (D.translate g) (E.translate g) := by
  obtain ⟨hne, u, hu, v, hv, hunit, hD, hE⟩ := hadj
  refine ⟨fun he => hne (HalfOpenLatticeBox.translate_injective g he),
    g+u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, g+v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
    hunit.translate g, ?_, ?_⟩
  · rw [hboxes u hu, hD]
  · rw [hboxes v hv, hE]

theorem literalSliceBox_translate {d : ℕ} (B : HalfOpenLatticeBox d) (g : Site d) (i : Fin d) (z : ℤ) :
    literalSliceBox (B.translate g) i (g i+z) = (literalSliceBox B i z).translate g := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    by_cases hji : j=i
    · subst j
      simp only [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_self,
        HalfOpenLatticeBox.translate, Pi.add_apply] <;> omega
    · simp only [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hji,
        HalfOpenLatticeBox.translate, Pi.add_apply]

/-- One route transports through the whole original literal interval.
The transverse monomial shifts every edge weight coherently. -/
def CommonIntervalOwnerRouting.transport {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (y : FreeBinaryShift 4) (g : Site 4)
    (hboxes : ∀ u ∈ runGeometryCells B, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    CommonIntervalOwnerRouting F y P (B.translate g) i (fun D => (owner D).translate g) where
  weight D E := chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) (T.weight D E)
  adjacent := by
    intro D E hne z hzlo hzhi
    have hweight : T.weight D E ≠ 0 := by
      intro he
      exact hne (by rw [he, map_zero])
    have hzlo' : B.lower i ≤ z-g i := by change g i+B.lower i ≤ z at hzlo; omega
    have hzhi' : z-g i < B.upper i := by change z < g i+B.upper i at hzhi; omega
    have hregion : runGeometryCells (literalSliceBox (B.translate g) i z) =
        (runGeometryCells (literalSliceBox B i (z-g i))).image (fun u => g+u) := by
      have hs := literalSliceBox_translate B g i (z-g i)
      rw [show g i+(z-g i) = z by omega] at hs
      rw [hs, runGeometryCells_translate_image]
    rw [hregion]
    apply ActualCarrierOwnersAdjacent.transport F x y g _ _ _ _ (T.adjacent D E hweight (z-g i) hzlo' hzhi')
    intro u hu
    exact hboxes u ((mem_runGeometryCells B u).mpr
      (((mem_literalSliceBox B i (z-g i) ⟨hzlo', hzhi'⟩ u).mp ((mem_runGeometryCells _ _).mp hu)).1))
  transverse := by
    intro D E hne
    have hweight : T.weight D E ≠ 0 := by
      intro he
      exact hne (by rw [he, map_zero])
    obtain ⟨j, hji, hface, htangent⟩ := T.transverse D E hweight
    refine ⟨j, hji, ?_, ?_⟩
    · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj] using hface
    · intro k hkj
      have hk := htangent k hkj
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
      omega
  balance := by
    intro z hzlo hzhi D
    have hzlo' : B.lower i ≤ z-g i := by change g i+B.lower i ≤ z at hzlo; omega
    have hzhi' : z-g i < B.upper i := by change z < g i+B.upper i at hzhi; omega
    have h := congrArg (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)) (T.balance (z-g i) hzlo' hzhi' D)
    simp only [map_sub, map_sum] at h
    have hc := actualProjectedSliceCharge_transport F x y P g (runGeometryCells B) (owner D) i (z-g i) hboxes
    rw [show g i+(z-g i) = z by omega, ← runGeometryCells_translate_image B g] at hc
    exact h.trans hc.symm

theorem CommonIntervalOwnerRouting.transport_weight_nonzero {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (y : FreeBinaryShift 4) (g : Site 4)
    (hboxes : ∀ u ∈ runGeometryCells B, F.boxAt y (g+u) = (F.boxAt x u).translate g) (D E : V) :
    (T.transport y g hboxes).weight D E ≠ 0 ↔ T.weight D E ≠ 0 := by
  change chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) (T.weight D E) ≠ 0 ↔ _
  constructor
  · intro hn hz
    exact hn (by rw [hz, map_zero])
  · intro hn hz
    apply hn
    apply chargeShift_injective (deleteAxisPalette P i) (Fin.removeNth i g)
    exact hz.trans (map_zero _).symm

theorem CommonIntervalOwnerRouting.transport_normalized_weight {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (y : FreeBinaryShift 4) (p q : Site 4)
    (hboxes : ∀ u ∈ runGeometryCells B, F.boxAt y (q-p+u) = (F.boxAt x u).translate (q-p)) (D E : V) :
    chargeShift (deleteAxisPalette P i) (-Fin.removeNth i q) ((T.transport y (q-p) hboxes).weight D E) =
      chargeShift (deleteAxisPalette P i) (-Fin.removeNth i p) (T.weight D E) := by
  change chargeShift _ _ (chargeShift _ _ _) = _
  rw [chargeShift_add]
  have he : -Fin.removeNth i q + Fin.removeNth i (q-p) = -Fin.removeNth i p := by
    funext j
    change -q (i.succAbove j) + (q (i.succAbove j) - p (i.succAbove j)) = -p (i.succAbove j)
    omega
  rw [he]

theorem FitsOrientedSharedFace.translate {D E B : HalfOpenLatticeBox 4} {j : Fin 4} {level : ℤ}
    (h : FitsOrientedSharedFace D E j level B) (g : Site 4) :
    FitsOrientedSharedFace (D.translate g) (E.translate g) j (g j+level) (B.translate g) := by
  obtain ⟨hD, hE, hlow, hupp, htangent⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply] using congrArg (fun n => g j+n) hD
  · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply] using congrArg (fun n => g j+n) hE
  · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_le_add_iff_left] using hlow
  · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_le_add_iff_left] using hupp
  · intro k hkj
    have hk := htangent k hkj
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    omega

/-- A selected positive carrier is a literal transportable certificate.
Its original tile tiling and numeric schedule slot are retained. -/
def GlobalRunCarrier.transport {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (y : FreeBinaryShift 4) (g : Site 4)
    (hboxes : ∀ u ∈ A.source, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    GlobalRunCarrier F y P slots extent clearance pitch guard where
  box := A.box.translate g
  negativeOwner := A.negativeOwner.translate g
  positiveOwner := A.positiveOwner.translate g
  face := A.face
  run := A.run
  level := g A.face+A.level
  source := A.source.image (fun u => g+u)
  adjacent := A.adjacent.transport F x y g A.source A.negativeOwner A.positiveOwner hboxes
  fits := A.fits.translate g
  slot := A.slot
  slot_lt := A.slot_lt
  crossed := by
    have h := A.crossed
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    omega
  lane := by
    intro j hjface hjrun
    have h := A.lane j hjface hjrun
    simp only [sharedFaceLower, HalfOpenLatticeBox.translate, Pi.add_apply]
    simp only [sharedFaceLower] at h
    omega
  tiling := by
    rw [HalfOpenLatticeBox.finsetCells_translate_image]
    exact A.tiling.translate_image g

theorem GlobalRunCarrier.transport_normal_interval {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (y : FreeBinaryShift 4) (g : Site 4)
    (hboxes : ∀ u ∈ A.source, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    (A.transport y g hboxes).box.lower A.run = g A.run+A.box.lower A.run ∧
      (A.transport y g hboxes).box.upper A.run = g A.run+A.box.upper A.run := ⟨rfl, rfl⟩

theorem FitsOrientedSharedFace.cells_subset_owners {D E B : HalfOpenLatticeBox 4} {j : Fin 4} {level : ℤ}
    (h : FitsOrientedSharedFace D E j level B) : B.cells ⊆ D.cells ∪ E.cells := by
  intro u hu
  obtain ⟨hD, hE, hlow, hupp, htangent⟩ := h
  by_cases hj : u j < level
  · left
    intro k
    by_cases hkj : k=j
    · subst k
      have huk := hu j
      constructor <;> omega
    · have hk := htangent k hkj
      have huk := hu k
      constructor <;> omega
  · right
    intro k
    by_cases hkj : k=j
    · subst k
      have huk := hu j
      constructor <;> omega
    · have hk := htangent k hkj
      have huk := hu k
      constructor <;> omega

/-- Once a source witness certifies an actual owner on both inputs, the
entire owner has the same transported assignment. -/
theorem actual_box_transport_on_owner {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (g w : Site d)
    (D : HalfOpenLatticeBox d) (hw : F.boxAt x w = D) (hw' : F.boxAt y (g+w) = D.translate g)
    {u : Site d} (hu : u ∈ D.cells) : F.boxAt y (g+u) = (F.boxAt x u).translate g := by
  have huorig : u ∈ (F.boxAt x w).cells := by rw [hw]; exact hu
  have hx : F.boxAt x u = D := (F.boxAt_agrees_on_box x huorig).trans hw
  have humem : g+u ∈ (F.boxAt y (g+w)).cells := by
    rw [hw', D.mem_translate_iff]
    exact hu
  have hy : F.boxAt y (g+u) = D.translate g := (F.boxAt_agrees_on_box y humem).trans hw'
  rw [hx]
  exact hy

theorem GlobalRunCarrier.box_assignment_transport {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (y : FreeBinaryShift 4) (g : Site 4)
    (hboxes : ∀ u ∈ A.source, F.boxAt y (g+u) = (F.boxAt x u).translate g)
    {u : Site 4} (hu : u ∈ A.box.finsetCells) : F.boxAt y (g+u) = (F.boxAt x u).translate g := by
  obtain ⟨_, w, hw, v, hv, _, hwD, hvE⟩ := A.adjacent
  rcases A.fits.cells_subset_owners ((A.box.mem_finsetCells_iff u).mp hu) with huD | huE
  · apply actual_box_transport_on_owner F x y g w A.negativeOwner hwD _ huD
    rw [hboxes w hw, hwD]
  · apply actual_box_transport_on_owner F x y g v A.positiveOwner hvE _ huE
    rw [hboxes v hv, hvE]

theorem GlobalRunCarrier.transport_actual_vector {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (y : FreeBinaryShift 4) (g : Site 4)
    (hboxes : ∀ u ∈ A.source, F.boxAt y (g+u) = (F.boxAt x u).translate g) (D : HalfOpenLatticeBox 4) :
    actualCarrierVector F y P (A.transport y g hboxes).box.finsetCells (D.translate g) =
      chargeShift P g (actualCarrierVector F x P A.box.finsetCells D) := by
  change actualCarrierVector F y P (A.box.translate g).finsetCells (D.translate g) = _
  rw [HalfOpenLatticeBox.finsetCells_translate_image]
  exact actualCarrierVector_transport F x y P g A.box.finsetCells D
    (fun u hu => A.box_assignment_transport y g hboxes hu)

theorem GlobalRunCarrier.transport_normalized_vector {nearFactor gap slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (y : FreeBinaryShift 4) (p q : Site 4)
    (hboxes : ∀ u ∈ A.source, F.boxAt y (q-p+u) = (F.boxAt x u).translate (q-p)) (D : HalfOpenLatticeBox 4) :
    normalizedActualCarrierVector F y P q (A.transport y (q-p) hboxes).box.finsetCells (D.translate (q-p)) =
      normalizedActualCarrierVector F x P p A.box.finsetCells D := by
  unfold normalizedActualCarrierVector
  rw [A.transport_actual_vector, chargeShift_add, show -q+(q-p) = -p by abel]

def VariableRunTemplate.translate {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) (g : Site d) : VariableRunTemplate (C.translate g) M base h0 where
  core := T.core
  tails := T.tails
  side_eq := T.side_eq
  bounds := T.bounds
  short_preserved := T.short_preserved
  active_variable := T.active_variable

theorem VariableRunTemplate.translate_rod {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) (g : Site d) (i : Fin d) :
    (T.translate g).rod i = (T.rod i).translate g := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    simp only [VariableRunTemplate.rod, VariableRunTemplate.translate, AlignedAnchorClass.translate,
      runGeometryRod, runGeometryBox, HalfOpenLatticeBox.translate, Pi.add_apply]
    abel

theorem VariableRunTemplate.exists_of_eq_translate {d M base h0 : ℕ} {C D : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) {g : Site d} (h : D = C.translate g) :
    ∃ T' : VariableRunTemplate D M base h0,
      T'.core = T.core ∧ T'.tails = T.tails ∧ ∀ i, T'.rod i = (T.rod i).translate g := by
  subst D
  exact ⟨T.translate g, rfl, rfl, T.translate_rod g⟩

theorem localCatalogueFamily_assembled_sites_near {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (R : Box d) (phase : Offset R)
    (margin : ℕ) (hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (label : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) {u : Site d}
    (hu : u ∈ (localCatalogueFamily F x R phase reach margin hx owner label).family.assembledBox.cells) :
    CoordinateDistLE (5*F.scale) u owner := by
  let T := localCatalogueFamily F x R phase reach margin hx owner label
  have hu' : u ∈ runGeometryCells T.family.assembledBox := (mem_runGeometryCells _ _).mpr hu
  rw [← T.family.cells_partition] at hu'
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hu'
  have huCopy := (mem_runGeometryCells _ _).mp ht
  rw [T.copy_box t] at huCopy
  let index := T.lower+offsetVector t
  have hwidth : (macroIndexBlockTranslate index T.shape).WidthAtMost 1 := by
    intro i
    have h := T.shape_width i
    change index i+T.shape.upper i-(index i+T.shape.lower i) ≤ (1 : ℤ)
    omega
  have hlow : (macroIndexBlockTranslate index T.shape).lower = index := by
    change index+T.shape.lower = index
    rw [T.shape_lower, add_zero]
  have hnear := macroCarrierBox_point_near_lower R phase hwidth hmesh huCopy
  rw [hlow] at hnear
  have hindex : periodicGridAnchor R phase index ∈ (F.boxAt x owner).cells :=
    (mem_actualOwnerIndexDomain F x R phase owner index).mp (Finset.mem_filter.mp (T.index_mem t)).1
  have h := hnear.triangle (actual_coarse_site_near_reference F x owner hindex)
  simpa only [show 2*F.scale+3*F.scale = 5*F.scale by omega] using h

/-- For an actual class run, the sampled box agreement required by the
whole-interval routing transporter follows from the bounded real chart. -/
def CommonIntervalOwnerRouting.transport_actual_class {nearFactor gap L S reach M base h0 : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    {R : Box 4} {phase : Offset R} {margin : ℕ}
    {hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin)}
    {source : Site 4} {label : LocalClassIndex F x R phase reach margin source}
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hsource : CoordinateDistLE S source p) (hL : 5*F.scale+S ≤ L)
    {P : Finset (Box 4)} {i : Fin 4} {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (template : VariableRunTemplate (localCatalogueFamily F x R phase reach margin hx source label).family M base h0)
    (T : CommonIntervalOwnerRouting F x P (template.rod i) i owner) :
    CommonIntervalOwnerRouting F y P ((template.rod i).translate (q-p)) i (fun D => (owner D).translate (q-p)) :=
  T.transport y (q-p) (fun _ hu => normalizedCoarseChartCode_site_transport F he
    (((localCatalogueFamily_assembled_sites_near F x R phase margin hx source label hmesh
      (template.rod_subset i ((mem_runGeometryCells _ _).mp hu))).triangle hsource).mono hL))

end ContinuousRectangleTilings
