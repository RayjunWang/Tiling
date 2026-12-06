import Theorems.RectangleTilingsCoherentRunTemplates

/-!
# Coherent compression of the complete actual owner-incidence vector

Each multi-tail piece has two genuinely variable axes. Normal owner
constancy retains both complete M-divisible intervals in each nonempty
actual owner fragment, so that fragment itself has zero charge. Thus the
literal geometric partition compresses the entire vector simultaneously.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def literalBoxIntersection {d : ℕ} (B D : HalfOpenLatticeBox d) : HalfOpenLatticeBox d :=
  ⟨fun i => max (B.lower i) (D.lower i), fun i => min (B.upper i) (D.upper i)⟩

theorem mem_literalBoxIntersection {d : ℕ} (B D : HalfOpenLatticeBox d) (z : Site d) :
    z ∈ (literalBoxIntersection B D).cells ↔ z ∈ B.cells ∧ z ∈ D.cells := by
  simp only [HalfOpenLatticeBox.cells, literalBoxIntersection, max_le_iff, lt_min_iff]
  aesop

theorem runGeometryCells_literalBoxIntersection {d : ℕ} (B D : HalfOpenLatticeBox d) :
    runGeometryCells (literalBoxIntersection B D) = runGeometryCells B ∩ runGeometryCells D := by
  ext z
  simp only [Finset.mem_inter, mem_runGeometryCells, mem_literalBoxIntersection]

/-- A nonempty actual owner fragment keeps the full normal side whenever
the owner label is constant along that side. -/
theorem NormalOwnerInvariant.intersection_full_axis {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {i : Fin d} (h : NormalOwnerInvariant F x B i)
    (D : HalfOpenLatticeBox d)
    (hnonempty : (actualCarrierFragment F x (runGeometryCells B) D).Nonempty) :
    (literalBoxIntersection B D).lower i = B.lower i ∧
      (literalBoxIntersection B D).upper i = B.upper i := by
  classical
  obtain ⟨z, hz⟩ := hnonempty
  obtain ⟨hzB, hzD⟩ := Finset.mem_filter.mp hz
  have hzB' := (mem_runGeometryCells _ _).mp hzB
  have hpositive : B.lower i < B.upper i := (hzB' i).1.trans_lt (hzB' i).2
  have hlabel (a : ℤ) (ha : B.lower i ≤ a ∧ a < B.upper i) :
      F.boxAt x (Function.update z i a) = D := by
    have he := h z hzB' _ (mem_box_normal_update B hzB' i a ha)
      (fun k hki => (Function.update_of_ne hki _ _).symm)
    exact he.symm.trans hzD
  have hlo := F.boxAt_contains x (Function.update z i (B.lower i)) i
  rw [hlabel _ ⟨le_rfl, hpositive⟩] at hlo
  simp only [Function.update_self] at hlo
  have hhi := F.boxAt_contains x (Function.update z i (B.upper i - 1)) i
  rw [hlabel _ ⟨by omega, by omega⟩] at hhi
  simp only [Function.update_self] at hhi
  exact ⟨max_eq_left hlo.1, min_eq_left (by omega)⟩

namespace VariableRunTemplate

variable {d M base h0 : ℕ} {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)

def piece (e : MacroVariant d) : HalfOpenLatticeBox d :=
  runGeometryPiece C.origin T.core (fun i => M * T.tails i) e

theorem piece_subset (e : MacroVariant d) : (T.piece e).cells ⊆ C.assembledBox.cells := by
  rw [T.assembled_box]
  exact runGeometryPiece_subset C.origin T.core (fun i => M * T.tails i) e

theorem piece_tail_width (e : MacroVariant d) (i : Fin d) (hi : e i = true) :
    (T.piece e).upper i - (T.piece e).lower i = ((M * T.tails i : ℕ) : ℤ) := by
  simp only [piece, runGeometryPiece, runGeometryBox, runPieceSides, hi, if_true, add_sub_cancel_left]

theorem tail_ne_zero_of_piece_nonempty (e : MacroVariant d) (i : Fin d) (hi : e i = true)
    (hnonempty : (T.piece e).cells.Nonempty) : T.tails i ≠ 0 := by
  obtain ⟨z, hz⟩ := hnonempty
  have hwidth : (0 : ℤ) < (T.piece e).upper i - (T.piece e).lower i := by
    have hi := hz i
    omega
  rw [T.piece_tail_width e i hi] at hwidth
  intro he
  simp only [he, Nat.mul_zero, Nat.cast_zero, lt_self_iff_false] at hwidth

theorem actualCarrierVector_partition {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d)) :
    actualCarrierVector F x P (runGeometryCells C.assembledBox) =
      fun D => ∑ e : MacroVariant d, actualCarrierVector F x P (runGeometryCells (T.piece e)) D := by
  classical
  funext D
  let weight (z : Site d) : RectangleChargeRing P :=
    if F.boxAt x z = D then Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial z) else 0
  have h : (∑ z ∈ runGeometryCells C.assembledBox, weight z) =
      ∑ e : MacroVariant d, ∑ z ∈ runGeometryCells (T.piece e), weight z := by
    rw [T.assembled_box, ← runGeometryCells_partition]
    exact Finset.sum_biUnion (by simpa only [Finset.coe_univ, piece] using
      runGeometryCells_pairwiseDisjoint C.origin T.core (fun i => M * T.tails i))
  simpa only [actualCarrierVector, actualCarrierFragment, finiteRegionCharge, Finset.sum_filter,
    weight] using h

end VariableRunTemplate

/-- Cancellation is proved separately at every actual owner identifier.
No independent replacement charge is selected for the different slots. -/
theorem actual_multi_tail_owner_charge_zero {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ A ∈ P, ∀ k : Fin 4, (A k : ℕ) ∣ M)
    (e : MacroVariant 4) (i j : Fin 4) (hij : i ≠ j) (hi : e i = true) (hj : e j = true)
    (D : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P (runGeometryCells (T.piece e)) D = 0 := by
  classical
  let B := T.piece e
  by_cases hn : (actualCarrierFragment F x (runGeometryCells B) D).Nonempty
  · obtain ⟨z, hz⟩ := hn
    have hn' : (actualCarrierFragment F x (runGeometryCells B) D).Nonempty := ⟨z, hz⟩
    have hzB := (mem_runGeometryCells _ _).mp (Finset.mem_filter.mp hz).1
    have hD : ∃ w, F.boxAt x w = D := ⟨z, (Finset.mem_filter.mp hz).2⟩
    have hB : B.cells.Nonempty := ⟨z, hzB⟩
    have hqi := T.tail_ne_zero_of_piece_nonempty e i hi hB
    have hqj := T.tail_ne_zero_of_piece_nonempty e j hj hB
    have hstable (k : Fin 4) (hk : T.tails k ≠ 0) : NormalOwnerInvariant F x B k :=
      (localCatalogueFamily_normalOwnerInvariant F x R phase reach margin hexcl owner q
        hmesh hreach k (T.active_variable k hk)).mono (T.piece_subset e)
    let K := literalBoxIntersection B D
    have hKi := (hstable i hqi).intersection_full_axis D hn'
    have hKj := (hstable j hqj).intersection_full_axis D hn'
    have hzK : z ∈ K.cells := (mem_literalBoxIntersection B D z).mpr
      ⟨hzB, (Finset.mem_filter.mp hz).2 ▸ F.boxAt_contains x z⟩
    have hvalid : ∀ k, K.lower k ≤ K.upper k := fun k => (hzK k).1.trans (hzK k).2.le
    have hiWidth : runSideLengths K i = M * T.tails i := by
      unfold runSideLengths
      rw [hKi.1, hKi.2, T.piece_tail_width e i hi, Int.toNat_natCast]
    have hjWidth : runSideLengths K j = M * T.tails j := by
      unfold runSideLengths
      rw [hKj.1, hKj.2, T.piece_tail_width e j hj, Int.toNat_natCast]
    unfold actualCarrierVector
    change finiteRegionCharge P (actualCarrierFragment F x (runGeometryCells B) D) = 0
    rw [actualCarrierFragment_eq_inter F x _ hD, ← runGeometryCells_literalBoxIntersection]
    change finiteRegionCharge P (runGeometryCells K) = 0
    rw [runGeometryBox_sideLengths K hvalid, finiteRegionCharge_runGeometryBox]
    rw [hP.rectangleCharge_eq_zero_of_two_multiple_sides M hM _ i j hij
      (by rw [hiWidth]; exact dvd_mul_right M _) (by rw [hjWidth]; exact dvd_mul_right M _), mul_zero]
  · have he : actualCarrierFragment F x (runGeometryCells B) D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change finiteRegionCharge P (actualCarrierFragment F x (runGeometryCells B) D) = 0
    simp only [he, finiteRegionCharge, Finset.sum_empty]

theorem macroVariant_core_single_or_multi {d : ℕ} (e : MacroVariant d) :
    e = (fun _ => false) ∨ (∃ i, e = runSingleVariant i) ∨
      ∃ i j, i ≠ j ∧ e i = true ∧ e j = true := by
  classical
  by_cases hn : ∃ i, e i = true
  · obtain ⟨i, hi⟩ := hn
    by_cases hm : ∃ j, j ≠ i ∧ e j = true
    · obtain ⟨j, hji, hj⟩ := hm
      exact Or.inr (Or.inr ⟨i, j, hji.symm, hi, hj⟩)
    · apply Or.inr ∘ Or.inl
      refine ⟨i, ?_⟩
      funext j
      by_cases hji : j = i
      · subst j; simp only [hi, runSingleVariant, decide_true]
      · have hj : e j = false := by
          cases he : e j
          · rfl
          · exact (hm ⟨j, hji, he⟩).elim
        simp only [hj, runSingleVariant, hji, decide_false]
  · apply Or.inl
    funext i
    cases he : e i
    · rfl
    · exact (hn ⟨i, he⟩).elim

theorem runSingleVariant_injective {d : ℕ} : Function.Injective (@runSingleVariant d) := by
  intro i j he
  have hi := congrFun he i
  exact of_decide_eq_true (by simpa only [runSingleVariant, decide_true] using hi.symm)

theorem sum_macroVariants_eq_core_add_single {d : ℕ} {A : Type*} [AddCommMonoid A]
    (charge : MacroVariant d → A)
    (hzero : ∀ e, (∃ i j, i ≠ j ∧ e i = true ∧ e j = true) → charge e = 0) :
    (∑ e : MacroVariant d, charge e) = charge (fun _ => false) + ∑ i : Fin d, charge (runSingleVariant i) := by
  classical
  let singles := (Finset.univ : Finset (Fin d)).image runSingleVariant
  let simple := insert (fun _ : Fin d => false) singles
  have hnot : (fun _ : Fin d => false) ∉ singles := by
    intro hmem
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hmem
    have hi := congrFun he i
    simp [runSingleVariant] at hi
  have hsum : (∑ e : MacroVariant d, charge e) = ∑ e ∈ simple, charge e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ simple)
    intro e _ he
    apply hzero e
    rcases macroVariant_core_single_or_multi e with hcore | hsingle | hmulti
    · exact (he (Finset.mem_insert.mpr (Or.inl hcore))).elim
    · obtain ⟨i, rfl⟩ := hsingle
      exact (he (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))).elim
    · exact hmulti
  rw [hsum, Finset.sum_insert hnot]
  congr 1
  exact Finset.sum_image (fun _ _ _ _ he => runSingleVariant_injective he)

/-- Exact compression of the entire actual incidence vector into one
compact grid carrier and at most four literal one-axis rods. -/
theorem actual_carrier_vector_core_add_rods {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ A ∈ P, ∀ k : Fin 4, (A k : ℕ) ∣ M) :
    actualCarrierVector F x P (runGeometryCells
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox) =
      fun D => actualCarrierVector F x P (runGeometryCells (runGeometryBox
          (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin T.core)) D +
        ∑ i : Fin 4, actualCarrierVector F x P (runGeometryCells (T.rod i)) D := by
  classical
  rw [T.actualCarrierVector_partition F x P]
  funext D
  have h := sum_macroVariants_eq_core_add_single
    (fun e : MacroVariant 4 => actualCarrierVector F x P (runGeometryCells (T.piece e)) D) (by
      intro e he
      obtain ⟨i, j, hij, hi, hj⟩ := he
      exact actual_multi_tail_owner_charge_zero F x R phase reach margin hexcl owner q
        hmesh hreach T hP hM e i j hij hi hj D)
  simpa only [VariableRunTemplate.piece, runGeometryPiece_core,
    runGeometryPiece_single, VariableRunTemplate.rod] using h

theorem VariableRunTemplate.core_originalGridTiling {d M base h0 : ℕ}
    {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)
    {P : Finset (Box d)} (A : ↥P)
    (hfringe : ∀ i, (A.val i : ℕ) ∣ (C.fringe i : ℕ))
    (hM : ∀ i, (A.val i : ℕ) ∣ M) :
    FiniteRegionTiling P (runGeometryCells (runGeometryBox C.origin T.core)) := by
  have hdvd := T.core_side_dvd A.val hfringe hM
  have hcells : (runGeometryBox C.origin T.core).finsetCells =
      runGeometryCells (runGeometryBox C.origin T.core) := by
    ext u; rw [HalfOpenLatticeBox.mem_finsetCells_iff, mem_runGeometryCells]
  rw [← hcells]
  obtain ⟨tiles, _, hd, hc⟩ := exists_multipleGridTiling (runGeometryBox C.origin T.core) A (by
    intro i
    change C.origin i ≤ C.origin i + (T.core i : ℤ)
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)) (by
    intro i
    change (A.val i : ℤ) ∣ C.origin i + (T.core i : ℤ) - C.origin i
    rw [add_sub_cancel_left]
    exact_mod_cast hdvd i)
  exact ⟨tiles, hd, hc⟩

/-- A neutral literal rectangular carrier routes on its genuine actual
shared faces. This generic form also applies to the retained compact core. -/
theorem exists_rectangular_owner_routing {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (P : Finset (Box d)) (B : HalfOpenLatticeBox d) (hB : B.cells.Nonempty)
    (hzero : finiteRegionCharge P (runGeometryCells B) = 0) :
    let slots := actualCarrierSlots F x (runGeometryCells B)
    ∃ f : ↥slots → ↥slots → RectangleChargeRing P,
      (∀ D E, f D E ≠ 0 → ActualCarrierOwnersAdjacent F x (runGeometryCells B) D.val E.val) ∧
      (∀ D E, f D E ≠ 0 → LatticeBoxesShareFace D.val E.val) ∧
      ∀ D, (∑ E, f E D) - (∑ E, f D E) = actualCarrierVector F x P (runGeometryCells B) D.val := by
  classical
  obtain ⟨z, hz⟩ := hB
  let r : ↥(actualCarrierSlots F x (runGeometryCells B)) :=
    ⟨F.boxAt x z, Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr hz, rfl⟩⟩
  obtain ⟨f, hf, hb⟩ := exists_edge_weights_of_zero_vertex_sum
    (fun D E : ↥(actualCarrierSlots F x (runGeometryCells B)) =>
      ActualCarrierOwnersAdjacent F x (runGeometryCells B) D.val E.val)
    r (actualCarrierOwners_connected F x B r)
    (fun D => actualCarrierVector F x P (runGeometryCells B) D.val) (by
      rw [Finset.sum_coe_sort, actualCarrierVector_sum]
      exact hzero)
  exact ⟨f, hf, fun D E hne => (hf D E hne).share_face, hb⟩

theorem exists_actual_compact_core_routing {d nearFactor gap M base h0 : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (h0pos : 0 < h0) {P : Finset (Box d)} (A : ↥P)
    (hAR : ∀ i, (A.val i : ℤ) ∣ (R i : ℤ)) (hM : ∀ i, (A.val i : ℕ) ∣ M) :
    let B := runGeometryBox
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin T.core
    let slots := actualCarrierSlots F x (runGeometryCells B)
    ∃ f : ↥slots → ↥slots → RectangleChargeRing P,
      (∀ D E, f D E ≠ 0 → ActualCarrierOwnersAdjacent F x (runGeometryCells B) D.val E.val) ∧
      (∀ D E, f D E ≠ 0 → LatticeBoxesShareFace D.val E.val) ∧
      ∀ D, (∑ E, f E D) - (∑ E, f D E) = actualCarrierVector F x P (runGeometryCells B) D.val := by
  let C := (localCatalogueFamily F x R phase reach margin hexcl owner q).family
  have hfringe := (localCatalogueFamily F x R phase reach margin hexcl owner q).fringe_dvd A.val hAR
  have htile := T.core_originalGridTiling A (fun i => by exact_mod_cast hfringe i) hM
  apply exists_rectangular_owner_routing F x P (runGeometryBox C.origin T.core) _ htile.charge_eq_zero
  refine ⟨C.origin, fun i => ⟨le_rfl, ?_⟩⟩
  change C.origin i < C.origin i + (T.core i : ℤ)
  exact lt_add_of_pos_right _ (by exact_mod_cast h0pos.trans_le (T.bounds i).1)

/-- A common physical routing for an exact literal interval. Its vertices
are the real owners in the bottom slice; its supports remain valid at
every height, and no preferred slice-dependent transfer is selected. -/
abbrev CommonIntervalSlot {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) :=
  ↥(actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i))))

structure CommonIntervalOwnerRouting {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (B : HalfOpenLatticeBox 4) (i : Fin 4)
    (owner : V → HalfOpenLatticeBox 4) where
  weight : V → V → RectangleChargeRing (deleteAxisPalette P i)
  adjacent : ∀ D E, weight D E ≠ 0 → ∀ z, B.lower i ≤ z → z < B.upper i →
    ActualCarrierOwnersAdjacent F x (runGeometryCells (literalSliceBox B i z)) (owner D) (owner E)
  transverse : ∀ D E, weight D E ≠ 0 → ∃ j, j ≠ i ∧
    ((owner D).upper j = (owner E).lower j ∨ (owner E).upper j = (owner D).lower j) ∧
      ∀ k ≠ j, max ((owner D).lower k) ((owner E).lower k) < min ((owner D).upper k) ((owner E).upper k)
  balance : ∀ z, B.lower i ≤ z → z < B.upper i → ∀ D,
    (∑ E, weight E D) - (∑ E, weight D E) =
      finiteRegionCharge (deleteAxisPalette P i)
        (projectedRegionSlice i z (actualCarrierFragment F x (runGeometryCells B) (owner D)))

theorem exists_actual_run_common_interval_routing {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (h0pos : 0 < h0) (hMpos : 0 < M) {P : Finset (Box 4)} (A : ↥P)
    (hAR : ∀ k, (A.val k : ℤ) ∣ (R k : ℤ)) (hM : ∀ k, (A.val k : ℕ) ∣ M)
    (i : Fin 4) (hi : T.tails i ≠ 0) :
    Nonempty (CommonIntervalOwnerRouting F x P (T.rod i) i
      (fun D : CommonIntervalSlot F x (T.rod i) i => D.val)) := by
  have hB := T.rod_nonempty h0pos hMpos i hi
  have hLpos : 0 < M * T.tails i := Nat.mul_pos hMpos (Nat.pos_of_ne_zero hi)
  have ha : (T.rod i).lower i ≤ (T.rod i).lower i ∧ (T.rod i).lower i < (T.rod i).upper i := by
    refine ⟨le_rfl, ?_⟩
    rw [T.rod_normal_length i]
    exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)
  have hstable := actual_variable_run_normalOwnerInvariant F x R phase reach margin hexcl owner q
    hmesh hreach T i hi
  have hzero := actual_variable_run_projected_neutral F x R phase reach margin hexcl owner q T A hAR hM
    i ((T.rod i).lower i)
  obtain ⟨f, hf, hface, hb⟩ := exists_common_interval_slice_routing F x P (T.rod i) hB
    i ((T.rod i).lower i) ha hstable hzero
  exact ⟨⟨f, hf, hface, hb⟩⟩

/-- The same interval routing recovers the exact four-dimensional fragment
vector after lifting through its unaltered normal interval. -/
theorem CommonIntervalOwnerRouting.lift_balance {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hstable : NormalOwnerInvariant F x B i)
    (L : ℕ) (hLpos : 0 < L) (hside : B.upper i = B.lower i + (L : ℤ))
    (hL : ∀ A ∈ P, (A i : ℕ) ∣ L) :
    ∀ D, (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight E D)) -
        (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight D E)) =
      actualCarrierVector F x P (runGeometryCells B) (owner D) := by
  have hbase : B.lower i < B.upper i := by
    rw [hside]; exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)
  exact common_interval_routing_lift_balance F x P B i hstable L hLpos hside hL
    owner T.weight (T.balance (B.lower i) le_rfl hbase)

end ContinuousRectangleTilings
