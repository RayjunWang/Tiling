import Theorems.RectangleTilingsNormalizedSignedCompactFamilies

/-!
# Literal core geometry read back from actual compact requests

The selected real joint class supplies original-grid divisibility and
padding against its complete actual radius-five source atlas. Bounds are
from the shared core template; the request anchor is its actual owner.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem WholeClassRunTuple.actual_core_geometry
    {nearFactor gap reach margin meshBound M base h0 A window N padding : ℕ}
    {P : Finset (Box 4)} {R : Box 4}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 9 * F.scale ≤ reach) (hmarginScale : margin ≤ F.scale)
    (original : ↥P) (hAR : ∀ i, (original.val i : ℤ) ∣ (R i : ℤ))
    (hM : ∀ i, (original.val i : ℕ) ∣ M) (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    let C := runGeometryBox (source + data.family.origin) data.template.core
    (∀ i, (padding : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (base + M + h0 : ℕ)) ∧
    (∀ i, (original.val i : ℤ) ∣ C.upper i - C.lower i) ∧
    ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i →
      (padding : ℤ) ≤ |C.lower i - level| ∧ (padding : ℤ) ≤ |C.upper i - level| := by
  dsimp only
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  obtain ⟨template, hcore, _, _⟩ := data.template.exists_of_eq_translate hfamily
  have horigin := congrArg AlignedAnchorClass.origin hfamily
  have hfringe := (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).fringe_dvd original.val hAR
  have hcorediv := template.core_side_dvd original.val (fun i => by exact_mod_cast hfringe i) hM
  have havoid := actual_selected_core_avoid_atlas (A := 5) F x R phase (hexcl x phase) source label
    hmesh hscale hreach hmarginScale template hpad hmargin
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change (padding : ℤ) ≤ (source + data.family.origin) i + (data.template.core i : ℤ) -
      (source + data.family.origin) i ∧
      (source + data.family.origin) i + (data.template.core i : ℤ) - (source + data.family.origin) i ≤ (base + M + h0 : ℕ)
    rw [add_sub_cancel_left]
    exact ⟨by exact_mod_cast hpad.trans (data.template.bounds i).1,
      by exact_mod_cast Nat.le_of_lt (data.template.bounds i).2.1⟩
  · intro i
    change (original.val i : ℤ) ∣ (source + data.family.origin) i + (data.template.core i : ℤ) - (source + data.family.origin) i
    rw [add_sub_cancel_left]
    rw [hcore] at hcorediv
    exact_mod_cast hcorediv i
  · simpa only [horigin, hcore] using havoid

end ContinuousRectangleTilings
