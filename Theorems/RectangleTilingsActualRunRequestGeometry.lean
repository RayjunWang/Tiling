import Theorems.RectangleTilingsActualCompactRequestFamilies

/-!
# Actual original-run owners inherit both literal endpoint guards

The selected whole class gives a common normal owner interval and actual
source endpoint avoidance. Every route owner is read back from the real
bottom-slice cover, so its literal normal endpoint padding is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem NormalOwnerInvariant.owner_interval_of_bottom
    {nearFactor gap : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    (hheight : B.lower i < B.upper i) {D : HalfOpenLatticeBox 4}
    (hD : D ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i)))) :
    D.lower i ≤ B.lower i ∧ B.upper i ≤ D.upper i := by
  obtain ⟨z, hz, hzD⟩ := Finset.mem_image.mp hD
  have hz' := (mem_literalSliceBox B i (B.lower i) ⟨le_rfl, hheight⟩ z).mp ((mem_runGeometryCells _ _).mp hz)
  have hlo := F.boxAt_contains x z i
  rw [hzD, hz'.2] at hlo
  let u := Function.update z i (B.upper i - 1)
  have hu : u ∈ B.cells := mem_box_normal_update B hz'.1 i _ (by omega)
  have he : F.boxAt x u = D := (h z hz'.1 u hu (by
    intro j hj
    simp only [u, Function.update_of_ne hj])).symm.trans hzD
  have hhi := F.boxAt_contains x u i
  rw [he] at hhi
  have hui : u i = B.upper i - 1 := Function.update_self _ _ _
  rw [hui] at hhi
  exact ⟨hlo.1, by omega⟩

theorem RelativeRunRouting.physical_bottom_owner_mem
    {nearFactor gap M A window N : ℕ} {P : Finset (Box 4)} {i : Fin 4}
    (data : RelativeRunRouting P i M A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (source : Site 4)
    (hreal : data.IsRealized F x source) (v : Fin data.count) :
    (data.owner v).translate source ∈ actualCarrierSlots F x
      (runGeometryCells (literalSliceBox (data.region.translate source) i ((data.region.translate source).lower i))) := by
  have h := hreal.choose_spec.2
  have hm : (data.owner v).translate source ∈ Finset.univ.image (fun v => (data.owner v).translate source) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  rw [← h] at hm
  change (data.owner v).translate source ∈ actualCarrierSlots F x
    (runGeometryCells (literalSliceBox (data.region.translate source) i (source i + data.region.lower i)))
  rw [literalSliceBox_translate, runGeometryCells_translate_image]
  exact hm

theorem WholeClassRunTuple.actual_run_owner_padding
    {nearFactor gap reach margin meshBound M base h0 A window N padding : ℕ}
    {P : Finset (Box 4)} {R : Box 4}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hmarginScale : margin ≤ F.scale)
    (hMpos : 0 < M) (hcore : base + M + h0 ≤ 3 * F.scale)
    (hpad : padding ≤ h0) (hmargin : padding ≤ margin)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (v : Fin (data.route i hi).count) :
    let B := (data.route i hi).region.translate source
    let D := ((data.route i hi).owner v).translate source
    EndpointBoundaryPadded (D.lower i) (D.upper i) (padding : ℤ) (B.lower i) ∧
      EndpointBoundaryPadded (D.lower i) (D.upper i) (padding : ℤ) (B.upper i) := by
  dsimp only
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  obtain ⟨template, hcoreEq, htailEq, hrod⟩ := data.template.exists_of_eq_translate hfamily
  let T := localCatalogueFamily F x R phase reach margin (hexcl x phase) source label
  have hreachMesh : 2 * meshBound ≤ reach := by nlinarith
  have hnormal : margin + meshBound + 1 ≤ reach := by have hp := F.scale_pos; nlinarith
  have hcoreBound (j : Fin 4) : template.core j ≤ 3 * F.scale := by
    rw [hcoreEq]
    exact (Nat.le_of_lt (data.template.bounds j).2.1).trans hcore
  have hactive : template.tails i ≠ 0 := by simpa only [htailEq] using hi
  have hregion : (data.route i hi).region.translate source = template.rod i := by
    rw [data.rod_eq i hi, hrod i]
  have hbottom := (data.route i hi).physical_bottom_owner_mem F x source (hreal.2 i hi) v
  rw [hregion] at hbottom
  have hstable := actual_variable_run_normalOwnerInvariant F x R phase reach margin (hexcl x phase)
    source label hmesh hreachMesh template i hactive
  have hheight : (template.rod i).lower i < (template.rod i).upper i := by
    rw [← hregion]
    have hh := (data.route i hi).region_positive i
    change source i + (data.route i hi).region.lower i < source i + (data.route i hi).region.upper i
    omega
  have hinterval := hstable.owner_interval_of_bottom hheight hbottom
  have havoid := T.original_run_actual_endpoint_avoidance source
    (actual_local_family_owner_anchors F x R phase (hexcl x phase) source label)
    (actual_local_family_chart_contains_nearby F x R phase (hexcl x phase) source label (by omega))
    hmesh hscale hreach hnormal template hpad hmargin
  have hp := template.original_run_bottom_owner_padding F x hMpos hcoreBound i hactive hbottom hinterval (havoid i)
  rw [hregion]
  exact hp

end ContinuousRectangleTilings
