import Theorems.RectangleTilingsOneSidedNativeOutlets

/-! The unchanged actual output of a cap/native producer is a legal old
inventory in a one-sided collar starting at the producer's literal face. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

theorem DirectedFacePacket.target_inventory_with_frame_margin
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M + gap) src dst) {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell dst).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (cell dst)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p j, ((H p).lower j = (cell dst).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell dst).lower j) ∧
        ((H p).upper j = (cell dst).upper j ∨ (gap : ℤ) ≤ (cell dst).upper j - (H p).upper j)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (gap : ℤ)) ∧
      ∀ p j, W.frame.box.lower j + (gap : ℤ) ≤ (H p).lower j ∧
        (H p).upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
  classical
  obtain ⟨H, hLiteral, hNested, hWidths, hBoundary, hSep⟩ := packet.exists_targetFragmentInventory W ha
  refine ⟨H, hLiteral, hNested, hWidths, hBoundary, hSep, ?_⟩
  intro p j
  have hSub : (H p).finsetCells ⊆ (W.trim (a * M) gap le_rfl).frame.box.finsetCells := by
    intro u hu
    exact packet.inside (Finset.mem_inter.mp (hLiteral ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)).2
  have hPositive (j : Fin 3) : (H p).lower j < (H p).upper j := by
    have hh := (hWidths p j).1
    have hp := Int.natCast_pos.mpr ha
    omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive hSub j
  have hg := W.frame.trim_clearance (a * M) gap le_rfl j
  change W.frame.box.lower j + (gap : ℤ) ≤ ((W.trim (a * M) gap le_rfl).frame.box).lower j ∧
    ((W.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ W.frame.box.upper j at hg
  omega

def ExteriorReceiver.sourceCollarStart {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (height : ℕ) : ℤ :=
  if X.reflected then R.lower 0 - (height : ℤ) else R.upper 0

theorem ExteriorReceiver.exists_sourceCollarInventory
    {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (ha : 0 < a) (hAxis : X.axis = 0)
    (hDepth : a * M + gap ≤ X.height) (height clear : ℕ) (hHeight : X.height ≤ height) (hClear : clear ≤ gap)
    (T : HalfOpenLatticeBox 2)
    (hFrame : ∀ j, T.lower j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ T.upper j) :
    let start := X.sourceCollarStart height
    let collar := tailPrismBox start height T
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn collar) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, (H p).lower 0 = start ∨ (clear : ℤ) ≤ (H p).lower 0 - start) ∧
      (∀ p, (H p).upper 0 = start + (height : ℤ) ∨ (clear : ℤ) ≤ start + (height : ℤ) - (H p).upper 0) ∧
      (∀ p j, (clear : ℤ) ≤ (H p).lower j.succ - T.lower j ∧
        (clear : ℤ) ≤ T.upper j - (H p).upper j.succ) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  classical
  intro start collar
  obtain ⟨H, hLiteral, hNest, hWidths, hBoundary, hSep, hMargin⟩ :=
    X.packet.target_inventory_with_frame_margin X.frame ha
  have hFA := X.frame_axis.trans hAxis
  have hLevel : X.frame.frame.level = if X.reflected then R.lower 0 else R.upper 0 := by
    simpa only [hAxis] using X.frame_level
  have hBoxLow := X.frame.frame.boxLower
  have hBoxHigh := X.frame.frame.boxUpper
  rw [hFA] at hBoxLow hBoxHigh
  have hClearInt := Int.ofNat_le.mpr hClear
  have hHeightInt := Int.ofNat_le.mpr hHeight
  have hDepthInt := Int.ofNat_le.mpr hDepth
  push_cast at hDepthInt
  have hNormal (p : Fin X.packet.count) :
      ((H p).lower 0 = start ∨ (clear : ℤ) ≤ (H p).lower 0 - start) ∧
      ((H p).upper 0 = start + (height : ℤ) ∨ (clear : ℤ) ≤ start + (height : ℤ) - (H p).upper 0) := by
    have hb := hBoundary p 0
    have hm := hMargin p 0
    have hn := hNest p 0
    cases hr : X.reflected <;>
      simp only [hr, Bool.false_eq_true, if_false, if_true] at hLevel <;>
      simp [hAxis, hr, HalfOpenLatticeBox.farLayerBox,
        HalfOpenLatticeBox.axisSlab] at hb hn <;>
      simp only [start, ExteriorReceiver.sourceCollarStart, hr, Bool.false_eq_true, if_false, if_true]
    · refine ⟨hb.1.imp id (fun hh => hClearInt.trans hh), Or.inr ?_⟩
      rw [hLevel] at hBoxHigh
      omega
    · refine ⟨Or.inr ?_, ?_⟩
      · rw [hLevel] at hBoxLow
        omega
      · rcases hb.2 with he | hg
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
  have hLateral (p : Fin X.packet.count) (j : Fin 2) :
      (clear : ℤ) ≤ (H p).lower j.succ - T.lower j ∧ (clear : ℤ) ≤ T.upper j - (H p).upper j.succ := by
    have hf := hFrame j
    have hm := hMargin p j.succ
    omega
  refine ⟨H, hLiteral, ?_, hWidths, (fun p => (hNormal p).1), (fun p => (hNormal p).2), hLateral, ?_⟩
  · intro p j
    have hw := hWidths p j
    have hp := Int.natCast_pos.mpr ha
    refine Fin.cases ?_ (fun j => ?_) j
    · have hn := hNormal p
      have hw := hWidths p 0
      change start ≤ (H p).lower 0 ∧ (H p).lower 0 ≤ (H p).upper 0 ∧ (H p).upper 0 ≤ start + (height : ℤ)
      rcases hn.1 with hl | hl <;> rcases hn.2 with hh | hh <;> omega
    · have hn := hLateral p j
      change T.lower j ≤ (H p).lower j.succ ∧ (H p).lower j.succ ≤ (H p).upper j.succ ∧ (H p).upper j.succ ≤ T.upper j
      have hw := hWidths p j.succ
      omega
  · intro p r hpr
    obtain ⟨j, hj | hj⟩ := hSep hpr
    · exact ⟨j, Or.inl (by omega)⟩
    · exact ⟨j, Or.inr (by omega)⟩

theorem ExteriorReceiver.sourceCollar_normal_geometry
    {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (height : ℕ) :
    (R.upper 0 ≤ X.sourceCollarStart height ∨ X.sourceCollarStart height + (height : ℤ) ≤ R.lower 0) ∧
    (if X.reflected then X.sourceCollarStart height + (height : ℤ) = R.lower 0
      else X.sourceCollarStart height = R.upper 0) := by
  cases hr : X.reflected <;> simp [ExteriorReceiver.sourceCollarStart, hr]

theorem ExteriorReceiver.sourceCollar_normal_phases
    {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (height period : ℕ) (phase : ℤ)
    (hPeriod : period ∣ height)
    (hFace : (if X.reflected then R.lower 0 else R.upper 0) ≡ phase [ZMOD (period : ℤ)]) :
    X.sourceCollarStart height ≡ phase [ZMOD (period : ℤ)] ∧
      X.sourceCollarStart height + (height : ℤ) ≡ phase [ZMOD (period : ℤ)] := by
  have hZero : (height : ℤ) ≡ 0 [ZMOD (period : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hPeriod)
  cases hr : X.reflected <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at hFace <;>
    simp only [ExteriorReceiver.sourceCollarStart, hr, Bool.false_eq_true, if_false, if_true]
  · exact ⟨hFace, by simpa only [add_zero] using hFace.add hZero⟩
  · exact ⟨by simpa only [sub_zero] using hFace.sub hZero,
      by simpa only [sub_add_cancel] using hFace⟩

end ContinuousRectangleTilings
