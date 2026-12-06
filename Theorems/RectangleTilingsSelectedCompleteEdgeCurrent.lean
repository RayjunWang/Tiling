import Theorems.RectangleTilingsActualSourceCurrentKeys

/-!
# Complete actual nonzero-edge currents of selected whole classes

The edge sum retains every active axis and both directed owner slots.
Its literal physical vector equals the four original rods together, also
at owners outside their supports. Zero relative edges are removed only
after proving that their full physical transfer is zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}

def chosenRunEdgeSigmaEquiv (data : WholeClassRunTuple P R M base h0 A window N) :
    ChosenDirectedRunEdge data ≃
      Σ i : {i : Fin 4 // data.template.tails i ≠ 0},
        Fin (data.route i.val i.property).count × Fin (data.route i.val i.property).count where
  toFun e := ⟨⟨e.axis, e.active⟩, e.fromIndex, e.toIndex⟩
  invFun e := ⟨e.1.val, e.1.property, e.2.1, e.2.2⟩
  left_inv e := by cases e; rfl
  right_inv e := by rcases e with ⟨⟨i, hi⟩, D, E⟩; rfl

def WholeClassRunTuple.physicalEdgeVector
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (source : Site 4) (e : ChosenDirectedRunEdge data) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  faceOwnerCharge (((data.route e.axis e.active).owner e.toIndex).translate source)
    (((data.route e.axis e.active).owner e.fromIndex).translate source) H
      (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
        (((data.route e.axis e.active).region.translate source).lower e.axis)
        (M * data.template.tails e.axis) (dvd_mul_right M _)
        (signedRunTransfer negative (chargeShift (deleteAxisPalette P e.axis) (Fin.removeNth e.axis source)
          ((data.route e.axis e.active).weight e.fromIndex e.toIndex))))

theorem WholeClassRunTuple.physicalEdgeVector_eq_zero
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (source : Site 4) (e : ChosenDirectedRunEdge data)
    (he : (data.route e.axis e.active).weight e.fromIndex e.toIndex = 0) (H : HalfOpenLatticeBox 4) :
    data.physicalEdgeVector hM negative source e H = 0 := by
  simp [physicalEdgeVector, he, signedRunTransfer, faceOwnerCharge]

theorem VariableRunTemplate.translated_rod_cells_empty_of_tail_zero
    {d : ℕ} {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)
    (source : Site d) (i : Fin d) (hi : T.tails i = 0) :
    runGeometryCells ((T.rod i).translate source) = ∅ := by
  have he := T.rod_normal_length i
  rw [hi, Nat.mul_zero, Nat.cast_zero, add_zero] at he
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hzi := (mem_runGeometryCells _ z).mp hz i
  change source i + (T.rod i).lower i ≤ z i ∧ z i < source i + (T.rod i).upper i at hzi
  omega

theorem WholeClassRunTuple.full_actual_all_signed_edge_vector
    {nearFactor gap meshBound reach : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (negative : Bool) (H : HalfOpenLatticeBox 4) :
    (∑ e : ChosenDirectedRunEdge data, data.physicalEdgeVector hM negative source e H) =
      ∑ i : Fin 4, signedRunTransfer negative
        (actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) H) := by
  let f := fun i : Fin 4 => signedRunTransfer negative
    (actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) H)
  have hzero (i : Fin 4) (hi : data.template.tails i = 0) : f i = 0 := by
    simp only [f, data.template.translated_rod_cells_empty_of_tail_zero source i hi,
      actualCarrierVector, actualCarrierFragment, Finset.filter_empty, finiteRegionCharge, Finset.sum_empty]
    cases negative <;> simp [signedRunTransfer]
  calc
    _ = ∑ i : {i : Fin 4 // data.template.tails i ≠ 0},
        ∑ e : Fin (data.route i.val i.property).count × Fin (data.route i.val i.property).count,
          data.physicalEdgeVector hM negative source ⟨i.val, i.property, e.1, e.2⟩ H := by
      let g := fun e : (Σ i : {i : Fin 4 // data.template.tails i ≠ 0},
          Fin (data.route i.val i.property).count × Fin (data.route i.val i.property).count) =>
        data.physicalEdgeVector hM negative source ⟨e.1.val, e.1.property, e.2.1, e.2.2⟩ H
      exact (Fintype.sum_equiv (chosenRunEdgeSigmaEquiv data) _ g (fun e => rfl)).trans
        (Fintype.sum_sigma g)
    _ = ∑ i : {i : Fin 4 // data.template.tails i ≠ 0}, f i.val := by
      apply Finset.sum_congr rfl
      intro i _
      have h := data.full_actual_signed_edge_vector F margin hexcl hmesh hreach x source hreal hMpos hM
        i.val i.property negative H
      dsimp only at h
      simp_rw [RelativeRunRouting.routing_weight] at h
      simpa only [WholeClassRunTuple.physicalEdgeVector, f, data.rod_eq] using h
    _ = ∑ i ∈ (Finset.univ : Finset (Fin 4)).filter (fun i => data.template.tails i ≠ 0), f i :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ i : Fin 4, f i := by
      apply Finset.sum_filter_of_ne
      intro i _ hn
      exact fun hz => hn (hzero i hz)

theorem WholeClassRunTuple.full_actual_all_nonzero_signed_edge_vector
    {nearFactor gap meshBound reach : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (negative : Bool) (H : HalfOpenLatticeBox 4) :
    (∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM negative source e.val H) =
      ∑ i : Fin 4, signedRunTransfer negative
        (actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) H) := by
  rw [← data.full_actual_all_signed_edge_vector F margin hexcl hmesh hreach x source hreal hMpos hM negative H]
  rw [← Finset.sum_subtype ((Finset.univ : Finset (ChosenDirectedRunEdge data)).filter
    (fun e => (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0)) (by simp)
      (fun e => data.physicalEdgeVector hM negative source e H)]
  apply Finset.sum_filter_of_ne
  intro e _ hn
  exact fun hz => hn (data.physicalEdgeVector_eq_zero hM negative source e hz H)

end

def MacroCoefficientCopy.negative {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) : Bool := decide (tag.coefficient < 0)

theorem signedRunTransfer_add {G : Type*} [AddCommGroup G] (negative : Bool) (a b : G) :
    signedRunTransfer negative (a + b) = signedRunTransfer negative a + signedRunTransfer negative b := by
  cases negative
  · rfl
  · change -(a + b) = -a + -b
    abel

theorem signedRunTransfer_sum {G ι : Type*} [AddCommGroup G] (negative : Bool) (S : Finset ι) (f : ι → G) :
    signedRunTransfer negative (∑ i ∈ S, f i) = ∑ i ∈ S, signedRunTransfer negative (f i) := by
  cases negative <;> simp [signedRunTransfer]

/-- The literal signed all-phase macrocurrent, with every original rod
replaced by its actual selected nonzero directed face transfers. -/
theorem signed_tagged_selected_actual_core_edge_current
    {nearFactor gap meshBound reach margin M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M) (reference : Site 4) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          let data := selectedActualClassData F margin (fun x phase => hexcl x tag phase)
            (selected tag) (hvalid tag) x phase D.lower q
          signedRunTransfer tag.negative (actualCarrierVector F x P (runGeometryCells
            (runGeometryBox (D.lower + data.family.origin) data.template.core)) (F.boxAt x reference)) +
            ∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM tag.negative D.lower e.val (F.boxAt x reference)) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hreplace (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b))
      (source : Site 4) (q : LocalClassIndex F x (tag.box a b) phase reach margin source) :
      let data := selectedActualClassData F margin (fun x phase => hexcl x tag phase)
        (selected tag) (hvalid tag) x phase source q
      signedRunTransfer tag.negative (actualCarrierVector F x P (runGeometryCells
        (runGeometryBox (source + data.family.origin) data.template.core)) (F.boxAt x reference)) +
        (∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM tag.negative source e.val (F.boxAt x reference)) =
        tag.sign • (actualCarrierVector F x P (runGeometryCells
          (runGeometryBox (source + data.family.origin) data.template.core)) (F.boxAt x reference) +
          ∑ i : Fin 4, actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) (F.boxAt x reference)) := by
    dsimp only
    let data := selectedActualClassData F margin (fun x phase => hexcl x tag phase)
      (selected tag) (hvalid tag) x phase source q
    have hreal := (actual_label_has_selected_whole_class F margin (fun x phase => hexcl x tag phase)
      (selected tag) (hvalid tag) x phase source q).choose_spec.2.1
    rw [MacroCoefficientCopy.sign, integerCopySign_smul_eq_signedRunTransfer]
    change signedRunTransfer tag.negative _ + _ = signedRunTransfer tag.negative _
    rw [signedRunTransfer_add, signedRunTransfer_sum]
    rw [data.full_actual_all_nonzero_signed_edge_vector F margin (fun x phase => hexcl x tag phase)
      (hmesh tag) hreach x source hreal hMpos hM tag.negative (F.boxAt x reference)]
  simp_rw [hreplace]
  exact signed_tagged_selected_actual_core_run_current F x palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hM reference

end ContinuousRectangleTilings
