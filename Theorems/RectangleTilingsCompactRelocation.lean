import Theorems.RectangleTilingsFiniteGraphRoutingCatalogue
import Theorems.RectangleTilingsRelocation
import Theorems.RectangleTilingsPositiveRunPlacement
import Theorems.RectangleTilingsGlobalRunPlacement

/-!
# Literal endpoint corrections for compact relocation

The hull stays in one actual owner stratum in the moving coordinate.
A common projected routing on this hull restricts to both end corrections.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- The entire physical sweep of a nonnegative displacement. -/
def compactRelocationHull {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (D : ℕ) :
    HalfOpenLatticeBox d :=
  B.axisSlab i (B.lower i) (B.upper i + (D : ℤ))

/-- The lower endpoint run contributes positively and the upper negatively
when the displaced carrier is used in place of the source carrier. -/
def compactRelocationRun {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (D : ℕ) (upper : Bool) :
    HalfOpenLatticeBox d :=
  let start := if upper then B.upper i else B.lower i
  B.axisSlab i start (start + (D : ℤ))

theorem compactRelocationRun_endpoints {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (D : ℕ) (upper : Bool) :
    let start := if upper then B.upper i else B.lower i
    (compactRelocationRun B i D upper).lower i = start ∧
      (compactRelocationRun B i D upper).upper i = start + (D : ℤ) := by
  simp [compactRelocationRun, HalfOpenLatticeBox.axisSlab]

private theorem runGeometryCells_eq_finsetCells {d : ℕ} (B : HalfOpenLatticeBox d) :
    runGeometryCells B = B.finsetCells := by
  ext u
  rw [mem_runGeometryCells, B.mem_finsetCells_iff]

private theorem axisSlab_of_own_bounds {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) :
    B.axisSlab i (B.lower i) (B.upper i) = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
  all_goals first
    | subst j; simp [HalfOpenLatticeBox.axisSlab]
    | simp [HalfOpenLatticeBox.axisSlab]

theorem compactRelocation_exact_owner_vector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (B : HalfOpenLatticeBox d) (i : Fin d) (D : ℕ) (hB : B.lower i ≤ B.upper i)
    (owner : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (runGeometryCells (B.translate (Pi.single i (D : ℤ)))) owner +
      actualCarrierVector F x P (runGeometryCells (compactRelocationRun B i D false)) owner -
      actualCarrierVector F x P (runGeometryCells (compactRelocationRun B i D true)) owner =
      actualCarrierVector F x P (runGeometryCells B) owner := by
  classical
  by_cases he : ∃ u, F.boxAt x u = owner
  · let length := (B.upper i - B.lower i).toNat
    have hlength : B.lower i + (length : ℤ) = B.upper i := by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hB)]
      omega
    have h := axisSlab_charge_relocation P B i (runGeometryCells owner) (B.lower i) length D
    rw [hlength, axisSlab_of_own_bounds] at h
    unfold actualCarrierVector
    rw [actualCarrierFragment_eq_inter F x _ he, actualCarrierFragment_eq_inter F x _ he,
      actualCarrierFragment_eq_inter F x _ he, actualCarrierFragment_eq_inter F x _ he]
    simp only [runGeometryCells_eq_finsetCells] at h ⊢
    simp only [compactRelocationRun, Bool.false_eq_true, if_false, if_true]
    abel_nf at h ⊢
    exact sub_eq_zero.mp (by
      linear_combination h)
  · have hzero (U : Finset (Site d)) : actualCarrierVector F x P U owner = 0 := by
      apply actualCarrierVector_eq_zero_outside
      intro hh
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hh
      exact he ⟨u, hu⟩
    simp only [hzero, add_zero, sub_zero]

theorem compactRelocation_grid_tiling {d : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (R : ↥P) (i : Fin d) (D : ℕ)
    (hB : ∀ j, B.lower j ≤ B.upper j)
    (hGrid : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) :
    let moved := B.translate (Pi.single i (D : ℤ))
    ∃ T : Finset (AnchoredBox P), (∀ A ∈ T, A.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = moved.finsetCells := by
  dsimp only
  apply exists_multipleGridTiling _ R
  · intro j
    have h := hB j
    change (Pi.single i (D : ℤ) : Site d) j + B.lower j ≤ (Pi.single i (D : ℤ) : Site d) j + B.upper j
    omega
  · intro j
    change (R.val j : ℤ) ∣
      (Pi.single i (D : ℤ) : Site d) j + B.upper j - ((Pi.single i (D : ℤ) : Site d) j + B.lower j)
    simpa only [add_sub_add_left_eq_sub] using hGrid j

theorem compactRelocationRun_nested_hull {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (D : ℕ) (upper : Bool) (hB : ∀ j, B.lower j ≤ B.upper j) :
    (compactRelocationRun B i D upper).IsNestedIn (compactRelocationHull B i D) := by
  intro j
  by_cases hj : j = i
  · subst j
    have hh := hB i
    cases upper <;>
      simp only [compactRelocationRun, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
        Function.update_self, Bool.false_eq_true, if_false, if_true] <;>
      omega
  · simp only [compactRelocationRun, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj, le_refl, true_and, and_true]
    exact hB j

/-- In a common coarse stratum every owner meeting the sweep contains
its full normal interval. This implies that all horizontal slices use
exactly the same owner map. -/
theorem normalOwnerInvariant_of_full_interval {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) (i : Fin d)
    (h : ∀ E ∈ actualCarrierSlots F x (runGeometryCells B),
      E.lower i ≤ B.lower i ∧ B.upper i ≤ E.upper i) :
    NormalOwnerInvariant F x B i := by
  classical
  intro u hu v hv hrest
  have hU := h (F.boxAt x u)
    (Finset.mem_image.mpr ⟨u, (mem_runGeometryCells _ _).mpr hu, rfl⟩)
  have hV : v ∈ (F.boxAt x u).cells := by
    intro j
    by_cases hj : j = i
    · subst j
      exact ⟨hU.1.trans (hv i).1, (hv i).2.trans_le hU.2⟩
    · simpa only [hrest j hj] using (F.boxAt_contains x u j)
  exact (F.boxAt_agrees_on_box x hV).symm

private theorem nested_cells_subset {d : ℕ} {A B : HalfOpenLatticeBox d}
    (h : A.IsNestedIn B) : A.cells ⊆ B.cells := by
  intro u hu i
  exact ⟨(h i).1.trans (hu i).1, (hu i).2.trans_le (h i).2.2⟩

private theorem literalSlice_axisSlab {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (lo hi z : ℤ) :
    literalSliceBox (B.axisSlab i lo hi) i z = literalSliceBox B i z := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
  all_goals first
    | subst j; simp [literalSliceBox, HalfOpenLatticeBox.axisSlab]
    | simp [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

/-- Restrict a common routing to a shorter literal interval, with the
same family of actual owners and the same projected weight on each edge. -/
def CommonIntervalOwnerRouting.restrict_axisSlab {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner)
    (lo hi : ℤ) (hlo : B.lower i ≤ lo) (hhi : hi ≤ B.upper i) :
    CommonIntervalOwnerRouting F x P (B.axisSlab i lo hi) i owner where
  weight := T.weight
  adjacent := by
    intro D E he z hzlo hzhi
    rw [literalSlice_axisSlab]
    simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hzlo hzhi
    exact T.adjacent D E he z (hlo.trans hzlo) (hzhi.trans_le hhi)
  transverse := T.transverse
  balance := by
    intro z hzlo hzhi D
    have hSlab := And.intro hzlo hzhi
    simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hzlo hzhi
    have hB : B.lower i ≤ z ∧ z < B.upper i := ⟨hlo.trans hzlo, hzhi.trans_le hhi⟩
    have he :
        projectedRegionSlice i z (actualCarrierFragment F x (runGeometryCells (B.axisSlab i lo hi)) (owner D)) =
          projectedRegionSlice i z (actualCarrierFragment F x (runGeometryCells B) (owner D)) := by
      rw [← projected_literalSlice_fragment F x _ i z hSlab,
        ← projected_literalSlice_fragment F x _ i z hB, literalSlice_axisSlab]
    rw [he]
    exact T.balance z hB.1 hB.2 D

private theorem compactRelocationRun_slab_hull {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d)
    (D : ℕ) (upper : Bool) :
    compactRelocationRun B i D upper = (compactRelocationHull B i D).axisSlab i
      (if upper then B.upper i else B.lower i) ((if upper then B.upper i else B.lower i) + (D : ℤ)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
  all_goals first
    | subst j; simp [compactRelocationRun, compactRelocationHull, HalfOpenLatticeBox.axisSlab]
    | simp [compactRelocationRun, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

/-- Both endpoint corrections inherit the exact same common routing. -/
def CommonIntervalOwnerRouting.compactRelocationRun {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {D : ℕ}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i owner)
    (hB : B.lower i ≤ B.upper i) (upper : Bool) :
    CommonIntervalOwnerRouting F x P (ContinuousRectangleTilings.compactRelocationRun B i D upper) i owner := by
  let start := if upper then B.upper i else B.lower i
  have hlo : (compactRelocationHull B i D).lower i ≤ start := by
    simpa only [compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self] using
      (show B.lower i ≤ start by dsimp only [start]; split <;> omega)
  have hhi : start + (D : ℤ) ≤ (compactRelocationHull B i D).upper i := by
    simpa only [compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self] using
      (show start + (D : ℤ) ≤ B.upper i + (D : ℤ) by dsimp only [start]; split <;> omega)
  let U := T.restrict_axisSlab start (start + (D : ℤ)) hlo hhi
  refine { weight := T.weight, adjacent := ?_, transverse := T.transverse, balance := ?_ }
  · rw [compactRelocationRun_slab_hull]
    exact U.adjacent
  · rw [compactRelocationRun_slab_hull]
    exact U.balance

@[simp]
theorem CommonIntervalOwnerRouting.compactRelocationRun_weight {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {D : ℕ}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i owner)
    (hB : B.lower i ≤ B.upper i) (upper : Bool) :
    (T.compactRelocationRun hB upper).weight = T.weight := rfl

theorem NormalOwnerInvariant.owner_mem_commonIntervalSlot_of_subset {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    (U : Finset (Site 4)) (hU : U ⊆ runGeometryCells B) {D : HalfOpenLatticeBox 4}
    (hD : D ∈ actualCarrierSlots F x U) :
    D ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i))) := by
  classical
  obtain ⟨u, hu, hDu⟩ := Finset.mem_image.mp hD
  have huB := (mem_runGeometryCells _ _).mp (hU hu)
  have hb : B.lower i ≤ B.lower i ∧ B.lower i < B.upper i :=
    ⟨le_rfl, (huB i).1.trans_lt (huB i).2⟩
  let v := Function.update u i (B.lower i)
  have hv := mem_box_normal_update B huB i (B.lower i) hb
  have hs : v ∈ (literalSliceBox B i (B.lower i)).cells :=
    (mem_literalSliceBox B i (B.lower i) hb v).mpr ⟨hv, Function.update_self ..⟩
  have he := h u huB v hv (fun j hj => (Function.update_of_ne hj _ _).symm)
  exact Finset.mem_image.mpr ⟨v, (mem_runGeometryCells _ _).mpr hs, he.symm.trans hDu⟩

private theorem projectedLatticeBox_axisSlab (B : HalfOpenLatticeBox 4) (i : Fin 4) (l u : ℤ) :
    projectedLatticeBox (B.axisSlab i l u) i = projectedLatticeBox B i := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, HalfOpenLatticeBox.axisSlab]

/-- The zero projected charge comes from the source carrier's actual
original-grid tiling. The hull itself is not used as a signed assumption. -/
theorem exists_compactRelocation_commonRouting {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (D : ℕ) (R : ↥P)
    (hB : ∀ j, B.lower j < B.upper j)
    (hGrid : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j)
    (hstable : NormalOwnerInvariant F x (compactRelocationHull B i D) i)
    (N : ℕ) (hN : Fintype.card (CommonIntervalSlot F x (compactRelocationHull B i D) i) ≤ N) :
    ∃ T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i
        (fun E : CommonIntervalSlot F x (compactRelocationHull B i D) i => E.val),
      ∀ E H, T.weight E H ∈ actualRunWeightCatalogue P i M N := by
  have hBzero : finiteRegionCharge P (runGeometryCells B) = 0 := by
    obtain ⟨T, _, hDisj, hCover⟩ := exists_multipleGridTiling B R (fun j => (hB j).le) hGrid
    rw [runGeometryCells_eq_finsetCells]
    exact (show FiniteRegionTiling P B.finsetCells from ⟨T, hDisj, hCover⟩).charge_eq_zero
  let W := compactRelocationHull B i D
  have hW (j : Fin 4) : W.lower j < W.upper j := by
    have h := hB j
    by_cases hj : j = i
    · subst j
      simp only [W, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self]
      omega
    · simpa only [W, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h
  have hzero := finiteRegionCharge_projectedSlice_eq_zero P i (B.lower i) _ hBzero
  have hp : projectedRegionSlice i (W.lower i) (runGeometryCells W) =
      projectedRegionSlice i (B.lower i) (runGeometryCells B) := by
    rw [projectedRegionSlice_box W i _ ⟨le_rfl, hW i⟩,
      projectedRegionSlice_box B i _ ⟨le_rfl, hB i⟩]
    exact congrArg HalfOpenLatticeBox.finsetCells (projectedLatticeBox_axisSlab B i _ _)
  exact exists_common_interval_routing_in_catalogue F x hP M hMpos hM W
    ⟨W.lower, fun j => ⟨le_rfl, hW j⟩⟩ i hstable N hN
    (by rw [hp]; exact hzero)

/-- The compact source chart bounds the number of common routing vertices,
independently of how far the selected residue slot lies in the stratum. -/
theorem compactRelocation_commonSlots_card_le {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (D A : ℕ) (p : Site 4)
    (hB : B.lower i < B.upper i)
    (hNear : ∀ z ∈ B.cells, CoordinateDistLE (A * F.scale) z p) :
    Fintype.card (CommonIntervalSlot F x (compactRelocationHull B i D) i) ≤ actualCoarseChartBound 4 A := by
  classical
  let W := compactRelocationHull B i D
  have hLo : W.lower i = B.lower i := by simp [W, compactRelocationHull, HalfOpenLatticeBox.axisSlab]
  have hEq : literalSliceBox W i (W.lower i) = literalSliceBox B i (B.lower i) := by
    rw [hLo]
    exact literalSlice_axisSlab B i _ _ _
  have hs : actualCarrierSlots F x (runGeometryCells (literalSliceBox W i (W.lower i))) ⊆
      nearbyAssignedBoxes F x A p := by
    rw [hEq]
    intro E hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hE
    have hz' := (mem_runGeometryCells _ _).mp hz
    have hzB := ((mem_literalSliceBox B i (B.lower i) ⟨le_rfl, hB⟩ z).mp hz').1
    exact nearbyAssignedBoxes_mem F x A p z (hNear z hzB)
  change Fintype.card ↥(actualCarrierSlots F x (runGeometryCells (literalSliceBox W i (W.lower i)))) ≤ _
  rw [Fintype.card_coe]
  exact (Finset.card_le_card hs).trans (nearbyAssignedBoxes_card_le F x A p)

private def literalPacketCells {m : ℕ} (B : Fin m → HalfOpenLatticeBox 4) : Finset (Site 4) :=
  Finset.univ.biUnion (fun k => (B k).finsetCells)

/-- A finite family of positive original-grid rods for one directed edge.
Every rod retains the exact physical run endpoints. -/
structure LiteralOwnerTransferPacket {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (i : Fin 4) (start : ℤ) (L : ℕ) (source target : HalfOpenLatticeBox 4)
    (w : RectangleChargeRing P) where
  count : ℕ
  box : Fin count → HalfOpenLatticeBox 4
  tile : Fin count → ↥P
  normal : ∀ k, (box k).lower i = start ∧ (box k).upper i = start + (L : ℤ)
  grid : ∀ k j, ((tile k).val j : ℤ) ∣ (box k).upper j - (box k).lower j
  disjoint : Pairwise fun k l => Disjoint (box k).cells (box l).cells
  fits : ∀ k, ∃ j ≠ i, ∃ level,
    FitsOrientedSharedFace source target j level (box k) ∨
      FitsOrientedSharedFace target source j level (box k)
  tiling : FiniteRegionTiling P (literalPacketCells box)
  charge : ∀ H, actualCarrierVector F x P (literalPacketCells box) H =
    faceOwnerCharge target source H w

def LiteralOwnerTransferPacket.region {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {i : Fin 4} {start : ℤ} {L : ℕ} {source target : HalfOpenLatticeBox 4}
    {w : RectangleChargeRing P} (T : LiteralOwnerTransferPacket F x P i start L source target w) :
    Finset (Site 4) := literalPacketCells T.box

private theorem actualAdjacent_reverse {d nearFactor gap : ℕ} {F : RegulatedFaceFamily d nearFactor gap}
    {x : FreeBinaryShift d} {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) : ActualCarrierOwnersAdjacent F x U E D := by
  obtain ⟨hne, u, hu, v, hv, ⟨j, hj, ht⟩, huD, hvE⟩ := h
  exact ⟨hne.symm, v, hv, u, hu, ⟨j, hj.symm, fun k hk => (ht k hk).symm⟩, hvE, huD⟩

private theorem placed_literal_positive_edge {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {i j : Fin 4} (hji : j ≠ i) {M a : ℕ}
    (hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M) {U : Finset (Site 4)}
    (D E : HalfOpenLatticeBox 4) (hadj : ActualCarrierOwnersAdjacent F x U D E)
    (level start : ℤ) (L : ℕ) (hL : M ∣ L)
    (axes : Fin 3 ≃ Fin 3) (hAxis : i.succAbove (axes 0) = j)
    (c : RectangleChargeRing (deleteAxisPalette P i)) (m K clearance guard : ℕ) (hm : m ≤ K)
    (hgen : ∀ origin gapSize, Nonempty (CenteredPositiveRunPacket P i axes M a hM
      (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c) origin gapSize start L hL m))
    (hNear : 1 ≤ nearFactor * F.scale) (hD : D.upper j = level) (hE : E.lower j = level)
    (hOverlap : ∀ k ≠ j, sharedFaceLower D E k < sharedFaceUpper D E k)
    (hExtent : a * M ≤ gap) (hCap : 2 * clearance + K * positiveFacePacketPitch M a guard ≤ gap)
    (hRange : sharedFaceLower D E i ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E i) :
    ∃ T : LiteralOwnerTransferPacket F x P i start L E D
        (projectedRunChargeMap P i M (fun C hC => hM C hC i) start L hL c), T.count = m := by
  classical
  let req : FaceRunPacketRequest P M a hM j level := ⟨i, axes, hAxis, start, L, hL, c, m, hgen⟩
  let packet : ScheduledFacePacket D E req K clearance guard 0 :=
    Classical.choice (hgen (faceRequestLaneOrigin D E req K clearance guard 0) guard)
  have hPre : 2 * clearance + (1 * K) * positiveFacePacketPitch M a guard ≤ gap := by
    simpa only [one_mul] using hCap
  have hCapacity := hadj.face_packet_capacity hNear j level hD hE hOverlap M a 1 K clearance guard hExtent hPre
  have hFit (k : Fin m) : FitsOrientedSharedFace D E j level (scheduledFaceBox packet k) :=
    packet.fits_shared_face (0 : Fin 1) hm hD hE hCapacity.1 hCapacity.2.1 hCapacity.2.2 hRange k
  have hFit' (k : Fin m) : FitsOrientedSharedFace D E (i.succAbove (axes 0)) level
      ((packet.box k).translate (Pi.single (i.succAbove (axes 0)) level)) := by
    rw [hAxis]
    exact hFit k
  have hDE : (∃ u, F.boxAt x u = D) ∧ (∃ v, F.boxAt x v = E) := by
    obtain ⟨_, u, _, v, _, _, hu, hv⟩ := hadj
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  obtain ⟨hTile, hCharge⟩ := packet.shifted_positive_owner_packet F x level D E hadj.1 hDE.1 hDE.2 hFit'
  have hEq : literalPacketCells (scheduledFaceBox packet) = packet.shiftedRegion level := by
    change (Finset.univ : Finset (Fin m)).biUnion
        (fun k => ((packet.box k).translate (Pi.single j level)).finsetCells) =
      ((Finset.univ : Finset (Fin m)).biUnion (fun k => (packet.box k).finsetCells)).image
        (fun u => Pi.single (i.succAbove (axes 0)) level + u)
    rw [hAxis]
    simp_rw [HalfOpenLatticeBox.finsetCells_translate_image]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    aesop
  refine ⟨{
    count := m
    box := scheduledFaceBox packet
    tile := packet.tile
    normal := ?_
    grid := ?_
    disjoint := fun _ _ hne => HalfOpenLatticeBox.disjoint_translate (packet.disjoint hne) _
    fits := fun k => ⟨j, hji, level, Or.inr (hFit k)⟩
    tiling := hEq.symm ▸ hTile
    charge := ?_ }, rfl⟩
  · intro k
    have hn := packet.normal k
    change ((packet.box k).translate (Pi.single j level)).lower i = start ∧
      ((packet.box k).translate (Pi.single j level)).upper i = start + (L : ℤ)
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_of_ne hji.symm, zero_add] using hn
  · intro k h
    have he : (scheduledFaceBox packet k).upper h - (scheduledFaceBox packet k).lower h =
        (packet.box k).upper h - (packet.box k).lower h := by
      simp [scheduledFaceBox, HalfOpenLatticeBox.translate]
    rw [he]
    exact packet.grid k h
  · intro H
    rw [hEq]
    exact hCharge H

def LiteralOwnerTransferPacket.reverse {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {i : Fin 4} {start : ℤ} {L : ℕ} {D E : HalfOpenLatticeBox 4} {w : RectangleChargeRing P}
    (T : LiteralOwnerTransferPacket F x P i start L D E w) :
    LiteralOwnerTransferPacket F x P i start L E D (-w) where
  count := T.count
  box := T.box
  tile := T.tile
  normal := T.normal
  grid := T.grid
  disjoint := T.disjoint
  fits := fun k => by
    obtain ⟨j, hj, level, h⟩ := T.fits k
    exact ⟨j, hj, level, h.symm⟩
  tiling := T.tiling
  charge := by
    classical
    intro H
    rw [T.charge]
    unfold faceOwnerCharge
    rw [neg_neg, add_comm]

private def LiteralOwnerTransferPacket.relabelCharge {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {i : Fin 4} {start : ℤ} {L : ℕ} {D E : HalfOpenLatticeBox 4} {w w' : RectangleChargeRing P}
    (T : LiteralOwnerTransferPacket F x P i start L D E w) (h : w = w') :
    LiteralOwnerTransferPacket F x P i start L D E w' where
  count := T.count
  box := T.box
  tile := T.tile
  normal := T.normal
  grid := T.grid
  disjoint := T.disjoint
  fits := T.fits
  tiling := T.tiling
  charge H := h ▸ T.charge H

/-- A single nonzero routed edge can be realized on its actual transverse
face. The projected generator is supplied in both orientations. -/
theorem exists_literalRoutedEdgePacket {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (D E : V) (hDE : T.weight D E ≠ 0)
    (M a L K clearance guard : ℕ) (hL : M ∣ L) (hPos : 0 < L)
    (hEnd : B.upper i = B.lower i + (L : ℤ))
    (hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M)
    (c : RectangleChargeRing (deleteAxisPalette P i))
    (hGen : ∀ (axes : Fin 3 ≃ Fin 3) level (negate : Bool), ∃ m ≤ K, ∀ origin gapSize,
      Nonempty (CenteredPositiveRunPacket P i axes M a hM
        (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) (signedRunTransfer negate c))
        origin gapSize (B.lower i) L hL m))
    (hNear : 1 ≤ nearFactor * F.scale) (hExtent : a * M ≤ gap)
    (hCap : 2 * clearance + K * positiveFacePacketPitch M a guard ≤ gap) :
    ∃ packet : LiteralOwnerTransferPacket F x P i (B.lower i) L (owner D) (owner E)
        (projectedRunChargeMap P i M (fun C hC => hM C hC i) (B.lower i) L hL c),
      packet.count ≤ K := by
  have hBpos : B.lower i < B.upper i := by
    rw [hEnd]
    exact lt_add_of_pos_right _ (by exact_mod_cast hPos)
  obtain ⟨j, hji, horient, hOverlap⟩ := T.transverse D E hDE
  obtain ⟨f, hf⟩ := Fin.exists_succAbove_eq hji
  let axes := Equiv.swap 0 f
  have hAxis : i.succAbove (axes 0) = j := by
    simpa only [axes, Equiv.swap_apply_left] using hf
  have hAdj := T.adjacent D E hDE (B.lower i) le_rfl hBpos
  have hRange := T.interval_inside_edge_owners hBpos D E hDE
  rw [hEnd] at hRange
  rcases horient with h | h
  · let level := (owner D).upper j
    obtain ⟨m, hm, hgen⟩ := hGen axes level true
    obtain ⟨packet, hcount⟩ := placed_literal_positive_edge F x hji hM
      (owner D) (owner E) hAdj level (B.lower i) L hL axes hAxis (-c) m K clearance guard hm
      (by simpa [signedRunTransfer] using hgen) hNear rfl h.symm hOverlap hExtent hCap hRange
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (B.lower i) L hL
    have he : -(Φ (-c)) = Φ c := by rw [map_neg, neg_neg]
    exact ⟨packet.reverse.relabelCharge he, hcount ▸ hm⟩
  · let level := (owner E).upper j
    obtain ⟨m, hm, hgen⟩ := hGen axes level false
    have hOverlap' (k : Fin 4) (hk : k ≠ j) :
        sharedFaceLower (owner E) (owner D) k < sharedFaceUpper (owner E) (owner D) k := by
      simpa only [sharedFaceLower, sharedFaceUpper, max_comm, min_comm] using hOverlap k hk
    have hRange' : sharedFaceLower (owner E) (owner D) i ≤ B.lower i ∧
        B.lower i + (L : ℤ) ≤ sharedFaceUpper (owner E) (owner D) i := by
      simpa only [sharedFaceLower, sharedFaceUpper, max_comm, min_comm] using hRange
    obtain ⟨packet, hcount⟩ := placed_literal_positive_edge F x hji hM
      (owner E) (owner D) (actualAdjacent_reverse hAdj) level (B.lower i) L hL axes hAxis c
      m K clearance guard hm (by simpa [signedRunTransfer] using hgen)
      hNear rfl h.symm hOverlap' hExtent hCap hRange'
    exact ⟨packet, hcount ▸ hm⟩

private theorem literalCorrection_edge_sum {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (M : ℕ) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (D : ℕ) (hD : 0 < D) (hMd : M ∣ D)
    (hB : ∀ j, B.lower j ≤ B.upper j) (upper : Bool)
    (hstable : NormalOwnerInvariant F x (compactRelocationHull B i D) i)
    (T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i
      (fun E : CommonIntervalSlot F x (compactRelocationHull B i D) i => E.val))
    (H : HalfOpenLatticeBox 4) :
    let run := compactRelocationRun B i D upper
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (run.lower i) D hMd
    let V := CommonIntervalSlot F x (compactRelocationHull B i D) i
    (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer upper (T.weight e.1 e.2)))) =
      signedRunTransfer upper (actualCarrierVector F x P (runGeometryCells run) H) := by
  classical
  dsimp only
  let W := compactRelocationHull B i D
  let run := compactRelocationRun B i D upper
  let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (run.lower i) D hMd
  let V := CommonIntervalSlot F x W i
  have hn := compactRelocationRun_nested_hull B i D upper hB
  by_cases hH : H ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox W i (W.lower i)))
  · let v : V := ⟨H, hH⟩
    let f (E G : V) := Φ (signedRunTransfer upper (T.weight E G))
    have hTerm (e : V × V) : faceOwnerCharge e.2.val e.1.val H (f e.1 e.2) =
        (if v = e.2 then f e.1 e.2 else 0) - (if v = e.1 then f e.1 e.2 else 0) := by
      have h1 : H = e.1.val ↔ v = e.1 := ⟨fun he => Subtype.ext he, congrArg Subtype.val⟩
      have h2 : H = e.2.val ↔ v = e.2 := ⟨fun he => Subtype.ext he, congrArg Subtype.val⟩
      unfold faceOwnerCharge
      rw [h1, h2]
      split <;> split <;> abel
    change (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (f e.1 e.2)) = _
    trans (∑ E, f E v) - (∑ E, f v E)
    · calc
        _ = ∑ e : V × V, ((if v = e.2 then f e.1 e.2 else 0) -
            (if v = e.1 then f e.1 e.2 else 0)) := Finset.sum_congr rfl (fun e _ => hTerm e)
        _ = _ := sum_edge_transfer_vector f v
    let T' := T.compactRelocationRun (hB i) upper
    have hEnd : run.upper i = run.lower i + (D : ℤ) := by
      rw [(compactRelocationRun_endpoints B i D upper).1, (compactRelocationRun_endpoints B i D upper).2]
    have hBase := T'.lift_balance (hstable.mono (nested_cells_subset hn)) D hD hEnd
      (fun A hA => (hM A hA i).trans hMd) v
    change (∑ E, Φ (T.weight E v)) - (∑ E, Φ (T.weight v E)) =
      actualCarrierVector F x P (runGeometryCells run) H at hBase
    cases upper
    · exact hBase
    · change (∑ E, Φ (-T.weight E v)) - (∑ E, Φ (-T.weight v E)) =
        -actualCarrierVector F x P (runGeometryCells run) H
      simp only [map_neg, Finset.sum_neg_distrib, ← hBase]
      abel
  · have hRun : H ∉ actualCarrierSlots F x (runGeometryCells run) := by
      intro he
      apply hH
      apply hstable.owner_mem_commonIntervalSlot_of_subset _ _ he
      intro u hu
      exact (mem_runGeometryCells _ _).mpr (nested_cells_subset hn ((mem_runGeometryCells _ _).mp hu))
    have hzero := actualCarrierVector_eq_zero_outside F x P (runGeometryCells run) hRun
    rw [hzero]
    have hz (e : V × V) :
        faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer upper (T.weight e.1 e.2))) = 0 := by
      have h1 : H ≠ e.1.val := fun he => hH (he.symm ▸ e.1.property)
      have h2 : H ≠ e.2.val := fun he => hH (he.symm ▸ e.2.property)
      simp [faceOwnerCharge, h1, h2]
    change (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer upper (T.weight e.1 e.2)))) = _
    calc
      _ = 0 := Finset.sum_eq_zero (fun e _ => hz e)
      _ = _ := by simp [signedRunTransfer]

/-- Both signed end corrections are realized by positively tiled rods
in actual owner pairs. A lower correction adds and an upper correction
subtracts its run vector, with both literal normal intervals retained. -/
theorem exists_positive_compactRelocationCorrections
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M a N : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) (i : Fin 4) :
    ∃ K : ℕ, ∀ {nearFactor gap : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (B : HalfOpenLatticeBox 4) (D : ℕ) (R : ↥P) (clearance guard : ℕ),
      let W := compactRelocationHull B i D
      let V := CommonIntervalSlot F x W i
      (∀ j, B.lower j < B.upper j) →
      (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      0 < D → ∀ hMd : M ∣ D,
      (∀ E ∈ actualCarrierSlots F x (runGeometryCells W),
        E.lower i ≤ W.lower i ∧ W.upper i ≤ E.upper i) →
      Fintype.card V ≤ N → 1 ≤ nearFactor * F.scale → a * M ≤ gap →
      2 * clearance + K * positiveFacePacketPitch M a guard ≤ gap →
      ∃ (T : CommonIntervalOwnerRouting F x P W i (fun E : V => E.val))
        (region : Bool → V × V → Finset (Site 4)),
        (∀ upper e, FiniteRegionTiling P (region upper e)) ∧
        (∀ upper e, T.weight e.1 e.2 = 0 → region upper e = ∅) ∧
        (∀ upper e, T.weight e.1 e.2 ≠ 0 →
          let start := (compactRelocationRun B i D upper).lower i
          let charge := projectedRunChargeMap P i M (fun C hC => hM C hC i)
            start D hMd (signedRunTransfer upper (T.weight e.1 e.2))
          ∃ packet : LiteralOwnerTransferPacket F x P i start D e.1.val e.2.val charge,
            packet.count ≤ K ∧ region upper e = packet.region) ∧
        (∀ H, actualCarrierVector F x P (runGeometryCells (B.translate (Pi.single i (D : ℤ)))) H +
          (∑ e : V × V, actualCarrierVector F x P (region false e) H) +
          (∑ e : V × V, actualCarrierVector F x P (region true e) H) =
            actualCarrierVector F x P (runGeometryCells B) H) := by
  classical
  let C := actualRunWeightCatalogue P i M N
  let signed := C ∪ C.image Neg.neg
  obtain ⟨K, hPacketBound⟩ := hP.uniform_shifted_run_packet_bound i M a hMpos ha haM hM signed
  refine ⟨K, ?_⟩
  intro nearFactor gap F x B D R clearance guard
  dsimp only
  intro hB hGrid hD hMd hOwner hN hNear hExtent hCap
  let W := compactRelocationHull B i D
  let V := CommonIntervalSlot F x W i
  have hstable := normalOwnerInvariant_of_full_interval F x W i hOwner
  obtain ⟨T, hT⟩ := exists_compactRelocation_commonRouting F x hP M hMpos hM
    B i D R hB hGrid hstable N hN
  have hSigned (c : RectangleChargeRing (deleteAxisPalette P i)) (hc : c ∈ C)
      (upper negate : Bool) : signedRunTransfer negate (signedRunTransfer upper c) ∈ signed := by
    cases upper <;> cases negate
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    · simpa only [signedRunTransfer, if_true, neg_neg] using (Finset.mem_union_left (C.image Neg.neg) hc)
  have hExists (upper : Bool) (e : V × V) (he : T.weight e.1 e.2 ≠ 0) :
      let start := (compactRelocationRun B i D upper).lower i
      let charge := projectedRunChargeMap P i M (fun C hC => hM C hC i)
        start D hMd (signedRunTransfer upper (T.weight e.1 e.2))
      ∃ packet : LiteralOwnerTransferPacket F x P i start D e.1.val e.2.val charge,
        packet.count ≤ K := by
    let run := compactRelocationRun B i D upper
    let Tr := T.compactRelocationRun (hB i).le upper
    have hEnd : run.upper i = run.lower i + (D : ℤ) :=
      (compactRelocationRun_endpoints B i D upper).2.trans
        (congrArg (fun z : ℤ => z + (D : ℤ)) (compactRelocationRun_endpoints B i D upper).1.symm)
    apply exists_literalRoutedEdgePacket F x Tr e.1 e.2 he M a D K clearance guard hMd hD
      hEnd hM (signedRunTransfer upper (T.weight e.1 e.2)) _ hNear hExtent hCap
    intro axes level negate
    obtain ⟨m, hm, hgen⟩ := hPacketBound axes _ (hSigned _ (hT e.1 e.2) upper negate) level
    exact ⟨m, hm, fun origin gapSize => hgen origin gapSize (run.lower i) D hMd⟩
  let packet (upper : Bool) (e : V × V) (he : T.weight e.1 e.2 ≠ 0) := (hExists upper e he).choose
  let region (upper : Bool) (e : V × V) : Finset (Site 4) :=
    if he : T.weight e.1 e.2 ≠ 0 then (packet upper e he).region else ∅
  have hVector (upper : Bool) (H : HalfOpenLatticeBox 4) :
      (∑ e : V × V, actualCarrierVector F x P (region upper e) H) =
        signedRunTransfer upper (actualCarrierVector F x P (runGeometryCells (compactRelocationRun B i D upper)) H) := by
    let start := (compactRelocationRun B i D upper).lower i
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) start D hMd
    trans ∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer upper (T.weight e.1 e.2)))
    · apply Finset.sum_congr rfl
      intro e _
      dsimp only [region]
      split
      · rename_i he
        exact (packet upper e he).charge H
      · rename_i he
        have hz : T.weight e.1 e.2 = 0 := not_ne_iff.mp he
        simp only [hz, signedRunTransfer, neg_zero, ite_self, map_zero, faceOwnerCharge]
        simp [actualCarrierVector, actualCarrierFragment, finiteRegionCharge]
    · exact literalCorrection_edge_sum F x M hM B i D hD hMd (fun j => (hB j).le) upper hstable T H
  refine ⟨T, region, ?_, ?_, ?_, ?_⟩
  · intro upper e
    dsimp only [region]
    split
    · rename_i he
      exact (packet upper e he).tiling
    · exact FiniteRegionTiling.empty P
  · intro upper e he
    simp [region, he]
  · intro upper e he
    exact ⟨packet upper e he, (hExists upper e he).choose_spec, by simp [region, he]⟩
  · intro H
    rw [hVector false H, hVector true H]
    simpa only [signedRunTransfer, Bool.false_eq_true, if_false, if_true, sub_eq_add_neg] using
      compactRelocation_exact_owner_vector F x P B i D (hB i).le H

/-- Place a compact carrier in an absolute residue slot to its right.
The exact sweep and both endpoint corrections stay in the supplied stratum. -/
theorem exists_compactRelocation_toResidueLane {d : ℕ} (M : ℕ) (hM : 0 < M)
    (B stratum : HalfOpenLatticeBox d) (i : Fin d) (hB : B.IsNestedIn stratum)
    (origin pitch clearance : ℤ) (slot : ℕ) (hClearance : 0 ≤ clearance)
    (hAfter : B.lower i < origin + (slot : ℤ) * pitch)
    (hWidth : B.upper i - B.lower i + (M : ℤ) + clearance ≤ pitch)
    (hLower : stratum.lower i + clearance ≤ origin + (slot : ℤ) * pitch)
    (hUpper : origin + ((slot : ℤ) + 1) * pitch ≤ stratum.upper i) :
    ∃ D : ℕ, 0 < D ∧ M ∣ D ∧
      let moved := B.translate (Pi.single i (D : ℤ))
      let lane := residueLaneStart M origin pitch (B.lower i) slot
      let hull := compactRelocationHull B i D
      moved.lower i = lane ∧ moved.upper i = lane + (B.upper i - B.lower i) ∧
      stratum.lower i + clearance ≤ moved.lower i ∧
      moved.upper i + clearance ≤ origin + ((slot : ℤ) + 1) * pitch ∧
      moved.IsNestedIn stratum ∧ hull.IsNestedIn stratum := by
  let lane := residueLaneStart M origin pitch (B.lower i) slot
  obtain ⟨hAt, hRound, hRes⟩ := residueLaneStart_spec M hM origin pitch (B.lower i) slot
  have hAt' : origin + (slot : ℤ) * pitch ≤ lane := hAt
  have hRound' : lane < origin + (slot : ℤ) * pitch + (M : ℤ) := hRound
  have hp : 0 < lane - B.lower i := by omega
  let D := (lane - B.lower i).toNat
  have hCast : (D : ℤ) = lane - B.lower i := Int.toNat_of_nonneg hp.le
  have hPos : 0 < D := by omega
  have hDiv : M ∣ D := by
    apply Int.natCast_dvd_natCast.mp
    rw [hCast]
    exact hRes.symm.dvd
  let moved := B.translate (Pi.single i (D : ℤ))
  let hull := compactRelocationHull B i D
  have hlo : moved.lower i = lane := by
    change (Pi.single i (D : ℤ) : Site d) i + B.lower i = lane
    simp only [Pi.single_eq_same]
    omega
  have hhi : moved.upper i = lane + (B.upper i - B.lower i) := by
    change (Pi.single i (D : ℤ) : Site d) i + B.upper i = lane + (B.upper i - B.lower i)
    simp only [Pi.single_eq_same]
    omega
  have hLeft : stratum.lower i + clearance ≤ moved.lower i := hLower.trans (hAt'.trans_eq hlo.symm)
  have hRight : moved.upper i + clearance ≤ origin + ((slot : ℤ) + 1) * pitch := by
    rw [hhi, add_mul, one_mul]
    omega
  have hMoved : moved.IsNestedIn stratum := by
    intro j
    by_cases he : j = i
    · subst j
      refine ⟨by omega, ?_, by omega⟩
      rw [hlo, hhi]
      have hh := (hB i).2.1
      omega
    · simpa only [moved, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_of_ne he, zero_add]
        using hB j
  have hHull : hull.IsNestedIn stratum := by
    intro j
    by_cases he : j = i
    · subst j
      have hh : hull.upper i = moved.upper i := by
        simp [hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab, moved, HalfOpenLatticeBox.translate,
          add_comm]
      have hl : hull.lower i = B.lower i := by
        simp [hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab]
      rw [hh, hl]
      exact ⟨(hB i).1, by have h := (hB i).2.1; omega, (hMoved i).2.2⟩
    · simpa only [hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he]
        using hB j
  exact ⟨D, hPos, hDiv, hlo, hhi, hLeft, hRight, hMoved, hHull⟩

/-- Any swept subregion of a prepared actual stratum inherits its full
normal-owner coverage at the new literal endpoints. -/
theorem full_actual_owner_interval_of_nested {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (i : Fin d) {W stratum : HalfOpenLatticeBox d} (hn : W.IsNestedIn stratum)
    (h : ∀ E ∈ actualCarrierSlots F x (runGeometryCells stratum),
      E.lower i ≤ stratum.lower i ∧ stratum.upper i ≤ E.upper i) :
    ∀ E ∈ actualCarrierSlots F x (runGeometryCells W), E.lower i ≤ W.lower i ∧ W.upper i ≤ E.upper i := by
  classical
  intro E hE
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hE
  have hu' : u ∈ runGeometryCells stratum :=
    (mem_runGeometryCells _ _).mpr (nested_cells_subset hn ((mem_runGeometryCells _ _).mp hu))
  have hfull := h E (Finset.mem_image.mpr ⟨u, hu', he⟩)
  exact ⟨hfull.1.trans (hn i).1, (hn i).2.2.trans hfull.2⟩

/-- The exact owner identities telescope through any finite sequence of
free-coordinate relocations, retaining the correction from each step. -/
theorem compactRelocation_compose_owner_vectors {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (n : ℕ) (box : ℕ → HalfOpenLatticeBox 4)
    (correction : ℕ → HalfOpenLatticeBox 4 → RectangleChargeRing P)
    (h : ∀ k < n, ∀ H, actualCarrierVector F x P (runGeometryCells (box (k + 1))) H +
      correction k H = actualCarrierVector F x P (runGeometryCells (box k)) H) :
    ∀ H, actualCarrierVector F x P (runGeometryCells (box n)) H +
      (∑ k ∈ Finset.range n, correction k H) =
        actualCarrierVector F x P (runGeometryCells (box 0)) H := by
  intro H
  let Q (k : ℕ) := actualCarrierVector F x P (runGeometryCells (box k)) H
  have hc (k : ℕ) (hk : k ∈ Finset.range n) : correction k H = Q k - Q (k+1) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact h k (Finset.mem_range.mp hk) H
  change Q n + (∑ k ∈ Finset.range n, correction k H) = Q 0
  rw [Finset.sum_congr rfl hc, Finset.sum_range_sub']
  abel

end ContinuousRectangleTilings
