import Theorems.RectangleTilingsActualWholeClassSelection

/-!
# Actual interval balance and positive packets from a selected whole class

The selected shared template is identified with a real actual class.
Active directions retain normal owner invariance and the exact lifted
four-dimensional incidence balance. Moving to the normalized source
frame leaves one fixed relative packet construction problem.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem relativeRunPhase_zero (R : Box 4) (phase : Offset R) : relativeRunPhase R phase 0 = phase := by
  funext i
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [relativeRunPhase_cast]
  change (offsetVector phase i-0) % (R i : ℤ) = offsetVector phase i
  rw [sub_zero]
  have hnonneg : (0 : ℤ) ≤ offsetVector phase i := Int.natCast_nonneg _
  have hlt : offsetVector phase i < (R i : ℤ) := by
    change ((phase i).val : ℤ) < (R i : ℤ)
    exact_mod_cast (phase i).isLt
  exact Int.emod_eq_of_lt hnonneg hlt

theorem WholeClassRunTuple.realized_normalized_input
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hwindow : reach+4*F.scale ≤ window)
    (x : FreeBinaryShift 4) (anchor : Site 4) :
    data.IsRealized F margin hexcl x anchor ↔ data.IsRealized F margin hexcl (shiftFree (-anchor) x) 0 := by
  have he := normalizedCoarseChartCode_translate F window (-anchor) x anchor
  rw [neg_add_cancel] at he
  exact data.isRealized_congr F margin hexcl hscale hwindow he.symm

theorem WholeClassRunTuple.normalized_actual_class
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hwindow : reach+4*F.scale ≤ window)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor) :
    ∃ label : ActualOwnerJointLabel F (shiftFree (-anchor) x) R data.phase reach margin 0,
      jointLabelRankCode label.val = data.rank ∧
      (localCatalogueFamily F (shiftFree (-anchor) x) R data.phase reach margin (hexcl _ _) 0 label).family = data.family := by
  have hnorm := (data.realized_normalized_input F margin hexcl hscale hwindow x anchor).mp hreal
  obtain ⟨phase, label, hphase, hrank, hfamily⟩ := hnorm.1
  rw [relativeRunPhase_zero] at hphase
  cases hphase
  exact ⟨label, hrank, by simpa only [AlignedAnchorClass.translate_zero] using hfamily⟩

theorem WholeClassRunTuple.normalOwnerInvariant
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    NormalOwnerInvariant F x ((data.route i hi).region.translate anchor) i := by
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  obtain ⟨template, _, htail, hrod⟩ := data.template.exists_of_eq_translate hfamily
  have hi' : template.tails i ≠ 0 := by rw [htail]; exact hi
  have hn := actual_variable_run_normalOwnerInvariant F x R phase reach margin (hexcl x phase) anchor label
    hmesh hreach template i hi'
  rw [hrod i, ← data.rod_eq i hi] at hn
  exact hn

theorem WholeClassRunTuple.actual_interval_length {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (anchor : Site 4) (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    ((data.route i hi).region.translate anchor).upper i = ((data.route i hi).region.translate anchor).lower i+
      ((M*data.template.tails i : ℕ) : ℤ) := by
  have h := data.template.rod_normal_length i
  rw [← data.rod_eq i hi] at h
  change anchor i+(data.route i hi).region.upper i = anchor i+(data.route i hi).region.lower i+_
  omega

/-- The chosen route has the exact full four-dimensional incidence
balance, through the unchanged literal normal interval. -/
theorem WholeClassRunTuple.lifted_actual_run_balance
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    let B := (data.route i hi).region.translate anchor
    let routing := (data.route i hi).routing F x anchor (hreal.2 i hi)
    ∀ D,
      (∑ E, projectedExtrusionChargeMap P i (B.lower i) (M*data.template.tails i)
        (fun C hC => (hM C hC i).trans (dvd_mul_right M _)) (routing.weight E D))-
      (∑ E, projectedExtrusionChargeMap P i (B.lower i) (M*data.template.tails i)
        (fun C hC => (hM C hC i).trans (dvd_mul_right M _)) (routing.weight D E)) =
      actualCarrierVector F x P (runGeometryCells B) (((data.route i hi).owner D).translate anchor) := by
  apply CommonIntervalOwnerRouting.lift_balance
    ((data.route i hi).routing F x anchor (hreal.2 i hi))
    (data.normalOwnerInvariant F margin hexcl hmesh hreach x anchor hreal i hi)
    (M*data.template.tails i) (Nat.mul_pos hMpos (Nat.pos_of_ne_zero hi))
    (data.actual_interval_length anchor i hi)

theorem WholeClassRunTuple.positive_packets_on_actual_interval
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (hP : TwoAxisCondition P) (a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (D E : Fin (data.route i hi).count)
    (negative : Bool) (axes : Fin 3 ≃ Fin 3) (level : ℤ) :
    ∃ m ≤ normalizedActualRunPositivePacketBound P hP i M a A hMpos ha haM hM,
      ∀ origin gap, Nonempty (CenteredPositiveRunPacket P i axes M a hM
        (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level)
          (signedRunTransfer negative (((data.route i hi).routing F x anchor (hreal.2 i hi)).weight D E))) origin gap
        (((data.route i hi).region.translate anchor).lower i) (M*data.template.tails i) (dvd_mul_right M _) m) := by
  obtain ⟨m, hm, hpacket⟩ := (data.route i hi).positive_packet_requests F x anchor (hreal.2 i hi)
    hP a hMpos ha haM hM D E negative axes level
  exact ⟨m, hm, fun origin gap => hpacket origin gap _ _ (dvd_mul_right M _)⟩

end ContinuousRectangleTilings
