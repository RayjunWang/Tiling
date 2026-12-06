import Theorems.RectangleTilingsBoundedPhysicalHoleFiller
import Theorems.RectangleTilingsRoutedPhysicalFiller
import Theorems.RectangleTilingsLongHoleExport

/-! Early floor control for literal long-hole ports, before physical counts. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule RoutedFragmentHoles

/-- The projected wrapper is filled from the actual cross-section of the
long hole and its rectangular face fragments. The long direction keeps
its entire original support and only its length divisibility is used. -/
theorem TwoAxisCondition.exists_filled_longHoleExport_four_withFloor_and_gap {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor bound : ℕ, ∃ room gap : ℕ, gapFloor ≤ gap ∧
      ∀ (B cap physical : HalfOpenLatticeBox 3) (periodAxis : Fin 3),
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j ∧
        physical.upper j - physical.lower j ≤ (bound : ℤ)) →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      ∀ (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * (M : ℕ) + gap) false true),
      Disjoint W.frame.box.finsetCells physical.finsetCells →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) +
        ((K * (a * (M : ℕ) + (M : ℕ) + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j) →
      ∀ (start : ℤ) (length : ℕ), (M : ℕ) ∣ length →
      let Q := ContinuousRectangleTilings.deleteAxisPalette P i
      ∃ T : DirectedFacePacket (K := K) Q (W.trim (a * (M : ℕ)) gap le_rfl)
          (finiteRegionCharge Q physical.finsetCells) gap,
        let inside := B.finsetCells ∩ T.region
        let whole := extrudedRegion i start length B.finsetCells
        let hole := extrudedRegion i start length physical.finsetCells
        let exported := extrudedRegion i start length inside
        FiniteRegionTiling P (extrudedRegion i start length T.region) ∧
        Disjoint hole exported ∧ (hole ∪ exported) ⊆ whole ∧
        FiniteRegionTiling P (whole \ (hole ∪ exported)) := by
  classical
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  have hQ := hP.deleteAxisPalette i
  obtain ⟨D, hD, fill⟩ := hQ.exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  have hMQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (i.succAbove j)
  obtain ⟨baseMinimum, hBaseMinimum, fill⟩ := fill M hMQ hDM
  let minimum := max baseMinimum floor
  have hBaseLe : baseMinimum ≤ minimum := le_max_left _ _
  have hFloor : floor ≤ minimum := le_max_right _ _
  have hMinimum : 0 < minimum := hBaseMinimum.trans_le hBaseLe
  let a := (minimum + 1) * (M : ℕ) + 1
  have ha : 0 < a := Nat.succ_pos _
  have hma : minimum ≤ a := by
    have hs := Nat.mul_le_mul_left (minimum + 1) M.pos
    simp only [Nat.mul_one] at hs
    dsimp only [a]
    omega
  have haM : Nat.ModEq (M : ℕ) a 1 := by
    show a % (M : ℕ) = 1 % (M : ℕ)
    simp [a, Nat.add_mod]
  obtain ⟨K, packet⟩ := hP.exists_longHoleExport_packets i (M : ℕ) a M.pos ha haM hM
  refine ⟨minimum, a, K, hMinimum, hFloor, hma, fun gapFloor bound => ?_⟩
  let limit := max bound (2 * (a * (M : ℕ)))
  obtain ⟨margin, separation, room, fill⟩ := fill (1 + K) limit
  let gap := max (max margin separation) gapFloor
  have hMarginGap : margin ≤ gap := (le_max_left margin separation).trans (le_max_left _ _)
  have hSeparationGap : separation ≤ gap := (le_max_right margin separation).trans (le_max_left _ _)
  refine ⟨room, gap, le_max_right _ _, ?_⟩
  intro B cap physical j hRoom hPeriod hNest hPhysical hBoundary W hAvoid hWide start length hLength
  have hB (j : Fin 3) : B.lower j ≤ B.upper j := by
    have hw := hRoom j
    omega
  obtain ⟨T, hPacket, hDisj, hInside, hZero, assemble⟩ := packet B cap physical j gap W hB
    hPeriod hNest.finsetCells_subset hAvoid hWide start length hLength
  refine ⟨T, hPacket, hDisj, hInside, assemble ?_⟩
  let cell (b : Bool) := if b then cap else B
  let f : Family (E := Unit) Q cell (M : ℕ) a K gap :=
    ⟨fun _ => false, fun _ => true, fun _ => W, fun _ => finiteRegionCharge Q physical.finsetCells, fun _ => T⟩
  let old : Finset Unit := {()}
  let oldBox : Unit → HalfOpenLatticeBox 3 := fun _ => physical
  let indices := f.allIndices old false
  let boxes := f.allBox oldBox false
  have hAvoid' (e : Unit) (_ : false = (f.outer e).frame.lowerCell ∨ false = (f.outer e).frame.upperCell) :
      Disjoint (f.outer e).frame.box.finsetCells (old.biUnion (fun p => (oldBox p).finsetCells)) := by
    change Disjoint W.frame.box.finsetCells (old.biUnion (fun p => (oldBox p).finsetCells))
    simpa [old, oldBox] using hAvoid
  have hGeom : Geometry baseMinimum limit margin (separation : ℤ) (B.lower 0) (depth B) (footprint B) indices boxes :=
    f.all_physical_geometry baseMinimum bound margin separation hBaseMinimum (hBaseLe.trans hma) hMarginGap hSeparationGap
      old oldBox false (hB 0) (fun _ _ => hNest)
      (fun _ _ j => ⟨(Int.ofNat_le.mpr hBaseLe).trans (hPhysical j).1, (hPhysical j).2⟩)
      (fun _ _ => hBoundary)
      (fun p _ q _ h => (h (Subsingleton.elim p q)).elim)
      (fun p q h => (h (Subsingleton.elim p q)).elim) hAvoid'
  have hEndpoint : false = W.frame.lowerCell ∨ false = W.frame.upperCell :=
    (W.key_pair false).mpr (Or.inl rfl)
  have hRead : (f.indices false).biUnion (fun p => (f.box false p).finsetCells) = B.finsetCells ∩ T.region := by
    have h := f.literal false () hEndpoint
    change B.finsetCells ∩ T.region = Finset.univ.biUnion (fun j => (f.box false ⟨(), j⟩).finsetCells) at h
    rw [h]
    ext u
    constructor
    · intro hu
      obtain ⟨⟨e, j⟩, _, hu⟩ := Finset.mem_biUnion.mp hu
      cases e
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
    · intro hu
      obtain ⟨j, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨⟨(), j⟩, (f.mem_indices false ⟨(), j⟩).mpr hEndpoint, hu⟩
  have hHoles : indices.biUnion (fun p => (boxes p).finsetCells) = physical.finsetCells ∪ (B.finsetCells ∩ T.region) := by
    change (f.allIndices old false).biUnion (fun p => (f.allBox oldBox false p).finsetCells) = _
    rw [f.all_union, hRead]
    simp [old, oldBox]
  have hCount : indices.card ≤ 1 + K := by
    simpa [indices, old] using f.all_count_le old false
  have hNormalWidth : room ≤ depth B := Int.ofNat_le.mp (by rw [depth_cast B (hB 0)]; exact hRoom 0)
  have hWhole : tailPrismCells (B.lower 0) (depth B) (footprint B).finsetCells = B.finsetCells := by
    rw [tailPrismCells_box, prism_eq B (hB 0)]
  have hFill := fill (footprint B) indices boxes (B.lower 0) (depth B)
    (fun j => hRoom j.succ) hNormalWidth hCount hGeom (by simpa only [hWhole, hHoles] using hZero)
  simpa only [hWhole, hHoles] using hFill

theorem TwoAxisCondition.exists_filled_longHoleExport_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ bound : ℕ, ∃ room gap : ℕ,
      ∀ (B cap physical : HalfOpenLatticeBox 3) (periodAxis : Fin 3),
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j ∧
        physical.upper j - physical.lower j ≤ (bound : ℤ)) →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      ∀ (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * (M : ℕ) + gap) false true),
      Disjoint W.frame.box.finsetCells physical.finsetCells →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) +
        ((K * (a * (M : ℕ) + (M : ℕ) + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j) →
      ∀ (start : ℤ) (length : ℕ), (M : ℕ) ∣ length →
      let Q := ContinuousRectangleTilings.deleteAxisPalette P i
      ∃ T : DirectedFacePacket (K := K) Q (W.trim (a * (M : ℕ)) gap le_rfl)
          (finiteRegionCharge Q physical.finsetCells) gap,
        let inside := B.finsetCells ∩ T.region
        let whole := extrudedRegion i start length B.finsetCells
        let hole := extrudedRegion i start length physical.finsetCells
        let exported := extrudedRegion i start length inside
        FiniteRegionTiling P (extrudedRegion i start length T.region) ∧
        Disjoint hole exported ∧ (hole ∪ exported) ⊆ whole ∧
        FiniteRegionTiling P (whole \ (hole ∪ exported)) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_filled_longHoleExport_four_withFloor_and_gap i
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, fill⟩ := fill M hM hDM floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun bound => ?_⟩
  obtain ⟨room, gap, _, fill⟩ := fill floor bound
  exact ⟨room, gap, fill⟩

end ContinuousRectangleTilings
