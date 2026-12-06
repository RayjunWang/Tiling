import Theorems.RectangleTilingsFiniteInterfaceLoads
import Theorems.RectangleTilingsIncidenceRouting
import Theorems.RectangleTilingsAxisBands
import Theorems.RectangleTilingsProjectedSliceBalance

/-!
# Coherent incidence vectors of actual complete carriers

The vector is obtained by partitioning one physical region by the actual
coarse-owner map. Grouping an aligned family preserves this entire vector
at once. When the original tile sides divide the macro mesh, every complete
family has an explicit original-grid tiling, and its incidence vector is
balanced. This concerns full carriers, before any independent slot choices.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def actualCarrierSlots {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (U : Finset (Site d)) : Finset (HalfOpenLatticeBox d) := by
  classical
  exact U.image (F.boxAt x)

def actualCarrierFragment {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (U : Finset (Site d)) (D : HalfOpenLatticeBox d) : Finset (Site d) := by
  classical
  exact U.filter (fun z => F.boxAt x z = D)

def actualCarrierVector {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d)) (U : Finset (Site d))
    (D : HalfOpenLatticeBox d) : RectangleChargeRing P :=
  finiteRegionCharge P (actualCarrierFragment F x U D)

theorem actualCarrierFragment_eq_inter {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (U : Finset (Site d)) {D : HalfOpenLatticeBox d} (hD : ∃ w, F.boxAt x w = D) :
    actualCarrierFragment F x U D = U ∩ runGeometryCells D := by
  classical
  obtain ⟨w, rfl⟩ := hD
  ext z
  simp only [actualCarrierFragment, Finset.mem_filter, Finset.mem_inter, mem_runGeometryCells]
  constructor
  · rintro ⟨hz, he⟩
    exact ⟨hz, he ▸ F.boxAt_contains x z⟩
  · rintro ⟨hz, hzD⟩
    exact ⟨hz, F.boxAt_agrees_on_box x hzD⟩

theorem actualCarrierVector_sum {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (P : Finset (Box d)) (U : Finset (Site d)) :
    (∑ D ∈ actualCarrierSlots F x U, actualCarrierVector F x P U D) = finiteRegionCharge P U := by
  classical
  unfold actualCarrierVector actualCarrierFragment finiteRegionCharge actualCarrierSlots
  exact Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) _

theorem actualCarrierVector_eq_zero_outside {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (P : Finset (Box d)) (U : Finset (Site d)) {D : HalfOpenLatticeBox d}
    (hD : D ∉ actualCarrierSlots F x U) : actualCarrierVector F x P U D = 0 := by
  classical
  have he : actualCarrierFragment F x U D = ∅ := by
    ext z
    simp only [actualCarrierFragment, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hz he
    exact hD (Finset.mem_image.mpr ⟨z, hz, he⟩)
  simp only [actualCarrierVector, he, finiteRegionCharge, Finset.sum_empty]

theorem AlignedAnchorClass.actualCarrierVector_eq_sum {d nearFactor gap : ℕ}
    (C : AlignedAnchorClass d) (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d)) :
    actualCarrierVector F x P (runGeometryCells C.assembledBox) =
      fun D => ∑ t : Offset C.count,
        actualCarrierVector F x P (runGeometryCells (C.copyBox t)) D := by
  classical
  funext D
  let weight (z : Site d) : RectangleChargeRing P :=
    if F.boxAt x z = D then Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial z) else 0
  have h : (∑ z ∈ runGeometryCells C.assembledBox, weight z) =
      ∑ t : Offset C.count, ∑ z ∈ runGeometryCells (C.copyBox t), weight z := by
    rw [← C.cells_partition]
    exact Finset.sum_biUnion (by simpa only [Finset.coe_univ] using C.cells_pairwiseDisjoint)
  simpa only [actualCarrierVector, actualCarrierFragment, finiteRegionCharge, Finset.sum_filter,
    weight] using h

theorem ActualAlignedFiber.fringe_dvd {d : ℕ} {mark : Site d → Fin d → Prop}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) (A : Box d)
    (hAR : ∀ i, (A i : ℤ) ∣ (R i : ℤ)) :
    ∀ i, (A i : ℤ) ∣ (T.family.fringe i : ℤ) := by
  intro i
  have hbox := congrArg (fun B : HalfOpenLatticeBox d => B.upper i - B.lower i)
    (T.copy_box T.family.zeroIndex)
  simp only [AlignedAnchorClass.copyBox, runGeometryBox, add_sub_cancel_left] at hbox
  rw [hbox]
  change (A i : ℤ) ∣
    (offsetVector phase i + ((T.lower + offsetVector T.family.zeroIndex) i + T.shape.upper i + 1) * (R i : ℤ)) -
      (offsetVector phase i + ((T.lower + offsetVector T.family.zeroIndex) i + T.shape.lower i) * (R i : ℤ))
  convert dvd_mul_of_dvd_right (hAR i) (T.shape.upper i + 1 - T.shape.lower i) using 1; ring

theorem AlignedAnchorClass.exists_originalGridTiling {d : ℕ} (C : AlignedAnchorClass d)
    {P : Finset (Box d)} (A : ↥P) (hA : ∀ i, (A.val i : ℤ) ∣ (C.fringe i : ℤ)) :
    ∃ tiles : Finset (AnchoredBox P), (∀ B ∈ tiles, B.tile = A) ∧
      (tiles : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      tiles.biUnion AnchoredBox.finsetCells = runGeometryCells C.assembledBox := by
  have hcells : C.assembledBox.finsetCells = runGeometryCells C.assembledBox := by
    ext z
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, mem_runGeometryCells]
  rw [← hcells]
  apply exists_multipleGridTiling C.assembledBox A
  · intro i
    change C.origin i ≤ C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · intro i
    change (A.val i : ℤ) ∣ C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) - C.origin i
    rw [add_sub_cancel_left, Nat.cast_mul]
    exact dvd_mul_of_dvd_left (hA i) _

theorem ActualAlignedFiber.actualCarrierVector_balanced {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    {mark : Site d → Fin d → Prop} {R : Box d} {phase : Offset R}
    {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) {P : Finset (Box d)} (A : ↥P)
    (hAR : ∀ i, (A.val i : ℤ) ∣ (R i : ℤ)) :
    (∑ D ∈ actualCarrierSlots F x (runGeometryCells T.family.assembledBox),
      actualCarrierVector F x P (runGeometryCells T.family.assembledBox) D) = 0 := by
  rw [actualCarrierVector_sum]
  obtain ⟨tiles, _, hd, hc⟩ := T.family.exists_originalGridTiling A (T.fringe_dvd A.val hAR)
  rw [← hc]
  exact finiteRegionCharge_tile_union tiles hd

theorem ownerJointCatalogue_full_vector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (chart : Finset (HalfOpenLatticeBox d))
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (P : Finset (Box d)) :
    (fun D => ∑ u ∈ ownerRepresentatives F x R phase reach margin I,
      finiteRegionCharge P (representativeCarrierPiece
        (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase (runGeometryCells D) u)) =
      fun D => ∑ q : ↥(ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase)),
        ∑ t : Offset (ownerJointCatalogue F x R phase reach margin I chart hexcl q).family.count,
          finiteRegionCharge P (runGeometryCells D ∩ runGeometryCells
            ((ownerJointCatalogue F x R phase reach margin I chart hexcl q).family.copyBox t)) := by
  funext D
  exact owner_joint_current_aggregate F x R phase reach margin I chart hexcl P (runGeometryCells D)

/-- Literal nearest-neighbor lattice sites, in either orientation. -/
def LatticeUnitAdjacent {d : ℕ} (u v : Site d) : Prop :=
  ∃ i, (v i = u i + 1 ∨ u i = v i + 1) ∧ ∀ j ≠ i, u j = v j

def BoxUnitAdjacent {d : ℕ} (B : HalfOpenLatticeBox d) (u v : Site d) : Prop :=
  u ∈ B.cells ∧ v ∈ B.cells ∧ LatticeUnitAdjacent u v

theorem BoxUnitAdjacent.symmetric {d : ℕ} (B : HalfOpenLatticeBox d) :
    Symmetric (BoxUnitAdjacent B) := by
  rintro u v ⟨hu, hv, i, hi, hrest⟩
  exact ⟨hv, hu, i, hi.symm, fun j hj => (hrest j hj).symm⟩

private theorem box_axis_path_up {d : ℕ} (B : HalfOpenLatticeBox d) (u : Site d)
    (i : Fin d) (a b : ℤ) (hab : a ≤ b)
    (hmem : ∀ n, a ≤ n → n ≤ b → Function.update u i n ∈ B.cells) :
    Relation.ReflTransGen (BoxUnitAdjacent B) (Function.update u i a) (Function.update u i b) := by
  have h : ∀ n (han : a ≤ n), n ≤ b →
      Relation.ReflTransGen (BoxUnitAdjacent B) (Function.update u i a) (Function.update u i n) := by
    intro n han
    induction n, han using Int.leInduction with
    | base => intro _; exact Relation.ReflTransGen.refl
    | succ n han ih =>
      intro hnb
      refine Relation.ReflTransGen.tail (ih (by omega)) ?_
      refine ⟨hmem n han (by omega), hmem (n + 1) (by omega) hnb, i, Or.inl ?_, ?_⟩
      · simp only [Function.update_self]
      · intro j hji
        simp only [Function.update_of_ne hji]
  exact h b hab le_rfl

private theorem box_axis_path {d : ℕ} (B : HalfOpenLatticeBox d) (u : Site d)
    (hu : u ∈ B.cells) (i : Fin d) (b : ℤ) (hb : B.lower i ≤ b ∧ b < B.upper i) :
    Relation.ReflTransGen (BoxUnitAdjacent B) u (Function.update u i b) := by
  have hmem (n : ℤ) (hn : min (u i) b ≤ n ∧ n ≤ max (u i) b) :
      Function.update u i n ∈ B.cells := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      have hui := hu i
      constructor <;> omega
    · simpa only [Function.update_of_ne hji] using hu j
  by_cases hub : u i ≤ b
  · simpa only [Function.update_eq_self] using box_axis_path_up B u i (u i) b hub
      (fun n hn hn' => hmem n (by rw [min_eq_left hub, max_eq_right hub]; exact ⟨hn, hn'⟩))
  · have hbu : b ≤ u i := by omega
    have hpath := box_axis_path_up B u i b (u i) hbu
      (fun n hn hn' => hmem n (by rw [min_eq_right hbu, max_eq_left hbu]; exact ⟨hn, hn'⟩))
    simpa only [Function.update_eq_self] using
      Relation.ReflTransGen.symmetric (BoxUnitAdjacent.symmetric B) hpath

/-- Every two sites of a literal integer rectangle are connected inside it
by nearest-neighbor steps. No size or positivity hypothesis is needed once
the two sites are supplied. -/
theorem HalfOpenLatticeBox.unit_connected {d : ℕ} (B : HalfOpenLatticeBox d)
    {u v : Site d} (hu : u ∈ B.cells) (hv : v ∈ B.cells) :
    Relation.ReflTransGen (BoxUnitAdjacent B) u v := by
  classical
  let flags (s : Finset (Fin d)) (j : Fin d) := if j ∈ s then v j else u j
  have hflags (s : Finset (Fin d)) : flags s ∈ B.cells := by
    intro j
    by_cases hj : j ∈ s
    · simpa only [flags, if_pos hj] using hv j
    · simpa only [flags, if_neg hj] using hu j
  have hpath (s : Finset (Fin d)) : Relation.ReflTransGen (BoxUnitAdjacent B) u (flags s) := by
    induction s using Finset.induction_on with
    | empty => simpa only [flags, Finset.notMem_empty, if_false] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen (BoxUnitAdjacent B) u u)
    | @insert i s his ih =>
      have he : Function.update (flags s) i (v i) = flags (insert i s) := by
        funext j
        by_cases hji : j = i
        · subst j; simp [flags]
        · simp [flags, hji]
      exact ih.trans (he ▸ box_axis_path B (flags s) (hflags s) i (v i) (hv i))
  simpa only [flags, Finset.mem_univ, if_true] using hpath Finset.univ

/-- A routed edge has actual unit-adjacent sites on its two different
owners, within the carrier itself. -/
def ActualCarrierOwnersAdjacent {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (U : Finset (Site d)) (D E : HalfOpenLatticeBox d) : Prop :=
  D ≠ E ∧ ∃ u ∈ U, ∃ v ∈ U,
    LatticeUnitAdjacent u v ∧ F.boxAt x u = D ∧ F.boxAt x v = E

private def actualCarrierOwnerIndex {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (U : Finset (Site d)) (z : Site d) (hz : z ∈ U) : ↥(actualCarrierSlots F x U) := by
  classical
  exact ⟨F.boxAt x z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩

private theorem actual_owner_path {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) {u v : Site d}
    (hpath : Relation.ReflTransGen (BoxUnitAdjacent B) u v)
    (hu : u ∈ runGeometryCells B) (hv : v ∈ runGeometryCells B) :
    Relation.ReflTransGen (fun D E : ↥(actualCarrierSlots F x (runGeometryCells B)) =>
      ActualCarrierOwnersAdjacent F x (runGeometryCells B) D.val E.val)
      (actualCarrierOwnerIndex F x _ u hu) (actualCarrierOwnerIndex F x _ v hv) := by
  classical
  revert hu hv
  induction hpath with
  | refl => intro _ _; exact Relation.ReflTransGen.refl
  | @tail v w hpath hvw ih =>
    intro hu hw
    have hv : v ∈ runGeometryCells B := (mem_runGeometryCells _ _).mpr hvw.1
    have first := ih hu hv
    by_cases he : F.boxAt x v = F.boxAt x w
    · exact first.trans (by
        have hi : actualCarrierOwnerIndex F x _ v hv = actualCarrierOwnerIndex F x _ w hw :=
          Subtype.ext he
        rw [hi])
    · exact Relation.ReflTransGen.tail first ⟨he, v, hv, w, hw, hvw.2.2, rfl, rfl⟩

/-- The actual coarse owners met by one rectangular carrier form a
connected face-incidence graph, using only edges witnessed inside it. -/
theorem actualCarrierOwners_connected {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) (r : ↥(actualCarrierSlots F x (runGeometryCells B))) :
    ∀ D : ↥(actualCarrierSlots F x (runGeometryCells B)),
      Relation.ReflTransGen (fun D E : ↥(actualCarrierSlots F x (runGeometryCells B)) =>
        ActualCarrierOwnersAdjacent F x (runGeometryCells B) D.val E.val) r D := by
  classical
  intro D
  obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp r.property
  obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp D.property
  have h := actual_owner_path F x B (B.unit_connected
    ((mem_runGeometryCells _ _).mp hu) ((mem_runGeometryCells _ _).mp hv)) hu hv
  have hr : actualCarrierOwnerIndex F x _ u hu = r := Subtype.ext heu
  have hD : actualCarrierOwnerIndex F x _ v hv = D := Subtype.ext hev
  simpa only [hr, hD] using h

/-- A complete original-grid carrier has a literal signed routing on its
actual coarse faces, preserving all its fragments simultaneously. -/
theorem ActualAlignedFiber.exists_actual_face_routing {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    {mark : Site d → Fin d → Prop} {R : Box d} {phase : Offset R}
    {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) {P : Finset (Box d)} (A : ↥P)
    (hAR : ∀ i, (A.val i : ℤ) ∣ (R i : ℤ)) :
    let slots := actualCarrierSlots F x (runGeometryCells T.family.assembledBox)
    ∃ f : ↥slots → ↥slots → RectangleChargeRing P,
      (∀ D E, f D E ≠ 0 → ActualCarrierOwnersAdjacent F x
        (runGeometryCells T.family.assembledBox) D.val E.val) ∧
      ∀ D, (∑ E, f E D) - (∑ E, f D E) =
        actualCarrierVector F x P (runGeometryCells T.family.assembledBox) D.val := by
  classical
  let U := runGeometryCells T.family.assembledBox
  have horigin : T.family.origin ∈ U := by
    apply (mem_runGeometryCells _ _).mpr
    intro i
    have hpos : 0 < ((T.family.fringe i : ℕ) * (T.family.count i : ℕ) : ℕ) :=
      Nat.mul_pos (T.family.fringe i).property (T.family.count i).property
    change T.family.origin i ≤ T.family.origin i ∧
      T.family.origin i < T.family.origin i + (((T.family.fringe i : ℕ) * (T.family.count i : ℕ) : ℕ) : ℤ)
    exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast hpos)⟩
  let r := actualCarrierOwnerIndex F x U T.family.origin horigin
  apply exists_edge_weights_of_zero_vertex_sum
    (fun D E : ↥(actualCarrierSlots F x U) => ActualCarrierOwnersAdjacent F x U D.val E.val)
    r (actualCarrierOwners_connected F x T.family.assembledBox r)
    (fun D => actualCarrierVector F x P U D.val)
  rw [Finset.sum_coe_sort]
  exact T.actualCarrierVector_balanced F x A hAR

/-- The owners share a genuine parallel face, with nonempty tangential
overlap. Its normal coordinate is a literal endpoint of both boxes. -/
def LatticeBoxesShareFace {d : ℕ} (D E : HalfOpenLatticeBox d) : Prop :=
  ∃ i, (D.upper i = E.lower i ∨ E.upper i = D.lower i) ∧
    ∀ j ≠ i, max (D.lower j) (E.lower j) < min (D.upper j) (E.upper j)

private theorem actual_boxes_share_face_up {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (u v : Site d) (i : Fin d) (hi : v i = u i + 1)
    (hrest : ∀ j ≠ i, u j = v j) (hne : F.boxAt x u ≠ F.boxAt x v) :
    (F.boxAt x u).upper i = (F.boxAt x v).lower i ∧
      ∀ j ≠ i, max ((F.boxAt x u).lower j) ((F.boxAt x v).lower j) <
        min ((F.boxAt x u).upper j) ((F.boxAt x v).upper j) := by
  let D := F.boxAt x u
  let E := F.boxAt x v
  have huD := F.boxAt_contains x u
  have hvE := F.boxAt_contains x v
  have hvNot : v ∉ D.cells := by
    intro hv
    exact hne (F.boxAt_agrees_on_box x hv).symm
  have huNot : u ∉ E.cells := by
    intro hu
    exact hne (F.boxAt_agrees_on_box x hu)
  have hDhi : D.upper i = v i := by
    have hbound : D.upper i ≤ v i := by
      by_contra hlt
      apply hvNot
      intro j
      by_cases hji : j = i
      · subst j
        have h := huD i
        change D.lower i ≤ u i ∧ u i < D.upper i at h
        exact ⟨by omega, by omega⟩
      · simpa only [← hrest j hji] using huD j
    have h := huD i
    change D.lower i ≤ u i ∧ u i < D.upper i at h
    omega
  have hElo : E.lower i = v i := by
    have hbound : u i < E.lower i := by
      by_contra hlt
      apply huNot
      intro j
      by_cases hji : j = i
      · subst j
        have h := hvE i
        change E.lower i ≤ v i ∧ v i < E.upper i at h
        exact ⟨by omega, by omega⟩
      · simpa only [hrest j hji] using hvE j
    have h := hvE i
    change E.lower i ≤ v i ∧ v i < E.upper i at h
    omega
  refine ⟨hDhi.trans hElo.symm, ?_⟩
  intro j hji
  have huj := huD j
  have hvj := hvE j
  change D.lower j ≤ u j ∧ u j < D.upper j at huj
  change E.lower j ≤ v j ∧ v j < E.upper j at hvj
  rw [← hrest j hji] at hvj
  change max (D.lower j) (E.lower j) < min (D.upper j) (E.upper j)
  omega

theorem ActualCarrierOwnersAdjacent.share_face {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) : LatticeBoxesShareFace D E := by
  obtain ⟨hne, u, _, v, _, ⟨i, hi, hrest⟩, hu, hv⟩ := h
  rw [← hu, ← hv] at hne ⊢
  rcases hi with hi | hi
  · obtain ⟨hnormal, htangent⟩ := actual_boxes_share_face_up F x u v i hi hrest hne
    exact ⟨i, Or.inl hnormal, htangent⟩
  · obtain ⟨hnormal, htangent⟩ := actual_boxes_share_face_up F x v u i hi
      (fun j hj => (hrest j hj).symm) hne.symm
    exact ⟨i, Or.inr hnormal, fun j hj => by
      simpa only [max_comm, min_comm] using htangent j hj⟩

theorem localCatalogueFamily_slots_subset {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach) :
    actualCarrierSlots F x (runGeometryCells
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox) ⊆
      localWitnessBoxes F x R phase reach owner := by
  classical
  intro D hD
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hD
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  obtain ⟨t, hzt, _⟩ := (T.family.partition z).mp ((mem_runGeometryCells _ _).mp hz)
  exact ownerJointCatalogue_support_in_witness_chart F x R phase reach margin
    (actualOwnerIndexDomain F x R phase owner) (localWitnessBoxes F x R phase reach owner)
    hexcl hmesh hreach q t hzt

/-- The full family vector, rather than just one slot description, is
supported on a uniformly bounded actual chart. -/
theorem localCatalogueFamily_slots_card_le {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (B : ℕ) (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreachScale : reach ≤ B * F.scale) :
    (actualCarrierSlots F x (runGeometryCells
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox)).card ≤
      actualCoarseChartBound d (4 + B) := by
  have hsub := localCatalogueFamily_slots_subset F x R phase reach margin hexcl owner q hmesh hreach
  have hchart := F.actualWitnessChart_card_le x R phase reach 4 B
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) owner
    (actual_owner_profile_origins_near F x R phase owner hscale) hreachScale
  exact (Finset.card_le_card hsub).trans hchart

def nonzeroEdgeDescriptions {V A : Type*} [Fintype V] [Zero A] (f : V → V → A) :
    Finset (V × V) := nonzeroDescriptions (fun p : V × V => f p.1 p.2)

theorem localCatalogueFamily_nonzero_routed_edges_card_le
    {d nearFactor gap meshBound : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (B : ℕ) (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreachScale : reach ≤ B * F.scale)
    {A : Type*} [Zero A]
    (f : ↥(actualCarrierSlots F x (runGeometryCells
        (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox)) →
      ↥(actualCarrierSlots F x (runGeometryCells
        (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox)) → A) :
    (nonzeroEdgeDescriptions f).card ≤ (actualCoarseChartBound d (4 + B)) ^ 2 := by
  classical
  have hc := localCatalogueFamily_slots_card_le F x R phase reach margin hexcl owner q
    hmesh hreach B hscale hreachScale
  unfold nonzeroEdgeDescriptions nonzeroDescriptions
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, pow_two]
  exact Nat.mul_le_mul hc hc

/-- Applying any additive invariant to one routing preserves its support
and all vertex balances. In particular slice currents at different heights
can all be obtained from the same full-carrier routing. -/
theorem map_face_routing {V A B : Type*} [Fintype V] [AddCommGroup A] [AddCommGroup B]
    (adj : V → V → Prop) (charge : V → A) (f : V → V → A)
    (hf : ∀ u v, f u v ≠ 0 → adj u v)
    (hbalance : ∀ v, (∑ u, f u v) - (∑ u, f v u) = charge v) (φ : A →+ B) :
    (∀ u v, φ (f u v) ≠ 0 → adj u v) ∧
      ∀ v, (∑ u, φ (f u v)) - (∑ u, φ (f v u)) = φ (charge v) := by
  constructor
  · intro u v hne
    apply hf u v
    intro he
    exact hne (by rw [he, map_zero])
  · intro v
    simpa only [map_sub, map_sum] using congrArg φ (hbalance v)

/-- One full-carrier routing simultaneously induces the exact projected
charge routing at every literal normal height. No slice representatives or
height phases are selected independently. -/
theorem actualCarrierRouting_projected_slices {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (U : Finset (Site 4))
    (f : ↥(actualCarrierSlots F x U) → ↥(actualCarrierSlots F x U) → RectangleChargeRing P)
    (hf : ∀ D E, f D E ≠ 0 → ActualCarrierOwnersAdjacent F x U D.val E.val)
    (hbalance : ∀ D, (∑ E, f E D) - (∑ E, f D E) = actualCarrierVector F x P U D.val)
    (i : Fin 4) (z : ℤ) :
    (∀ D E, projectedSliceChargeMap P i z (f D E) ≠ 0 →
      ActualCarrierOwnersAdjacent F x U D.val E.val) ∧
      ∀ D, (∑ E, projectedSliceChargeMap P i z (f E D)) -
          (∑ E, projectedSliceChargeMap P i z (f D E)) =
        finiteRegionCharge (deleteAxisPalette P i)
          (projectedRegionSlice i z (actualCarrierFragment F x U D.val)) := by
  have h := map_face_routing (fun D E : ↥(actualCarrierSlots F x U) =>
    ActualCarrierOwnersAdjacent F x U D.val E.val)
    (fun D => actualCarrierVector F x P U D.val) f hf hbalance (projectedSliceChargeMap P i z)
  exact ⟨h.1, fun D => (h.2 D).trans (projectedSliceChargeMap_finiteRegion P i z _ )⟩

theorem original_side_dvd_expandedBox {d : ℕ} (a b : ℕ+) (A : Box d) (e : MacroVariant d) :
    ∀ i, (A i : ℤ) ∣ (expandedBox a b A e i : ℤ) := by
  intro i
  refine ⟨(macroSideScale a b (e i) : ℤ), ?_⟩
  change ((macroSideScale a b (e i) * A i : ℕ+) : ℤ) = _
  simp only [PNat.mul_coe, Nat.cast_mul]
  ring

/-- End-to-end coherent routing for one real owner catalogue class. The
balance is the charge of its literal physical intersection with each
actual coarse owner. The bounded number of nonzero transfers is derived
from the real witness chart and is independent of the coarse scale. -/
theorem exists_uniform_actual_catalogue_routing {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (B : ℕ) (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreachScale : reach ≤ B * F.scale)
    {P : Finset (Box d)} (A : ↥P) (hAR : ∀ i, (A.val i : ℤ) ∣ (R i : ℤ)) :
    let T := localCatalogueFamily F x R phase reach margin hexcl owner q
    let U := runGeometryCells T.family.assembledBox
    let slots := actualCarrierSlots F x U
    ∃ f : ↥slots → ↥slots → RectangleChargeRing P,
      (∀ D E, f D E ≠ 0 → ActualCarrierOwnersAdjacent F x U D.val E.val) ∧
      (∀ D E, f D E ≠ 0 → LatticeBoxesShareFace D.val E.val) ∧
      (∀ D, (∑ E, f E D) - (∑ E, f D E) =
        finiteRegionCharge P (U ∩ runGeometryCells D.val)) ∧
      (nonzeroEdgeDescriptions f).card ≤ (actualCoarseChartBound d (4 + B)) ^ 2 := by
  classical
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  obtain ⟨f, hf, hb⟩ := T.exists_actual_face_routing F x A hAR
  refine ⟨f, hf, fun D E h => (hf D E h).share_face, ?_, ?_⟩
  · intro D
    rw [hb]
    unfold actualCarrierVector
    rw [actualCarrierFragment_eq_inter F x _ (by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp D.property
      exact ⟨z, hz⟩)]
  · exact localCatalogueFamily_nonzero_routed_edges_card_le F x R phase reach margin hexcl owner q
      hmesh hreach B hscale hreachScale f

end ContinuousRectangleTilings
