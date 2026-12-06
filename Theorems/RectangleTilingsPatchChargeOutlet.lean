import Theorems.RectangleTilingsAttachExteriorCharts
import Theorems.RectangleTilingsRoutedPhysicalFillerFloors

/-! A bounded local chart sends exactly its own projected charge through a literal face. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.charge_mem_boundedCatalogue {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {N : ℕ} (hN : A.count ≤ N) :
    finiteRegionCharge P region ∈ boundedChargeSumCatalogue (boxChargeCatalogueThree P M) N := by
  rw [← A.cover]
  apply hP.boxUnion_charge_mem_boundedCatalogue_three M hMpos hM hN
  intro v _ w _ hne
  exact Finset.disjoint_left.mpr (fun x hv hw =>
    Set.disjoint_left.mp (A.disjoint hne) (((A.cell v).mem_finsetCells_iff x).mp hv)
      (((A.cell w).mem_finsetCells_iff x).mp hw))

namespace ExteriorFatChart

variable {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)

def withReceiver (B : HalfOpenLatticeBox 3) : Option (Fin A.count) → HalfOpenLatticeBox 3
  | .none => B
  | .some j => A.cell j

end ExteriorFatChart

/-- Only the charge catalogue for this bounded local chart enters the
width of its outlet. The second fragment is in the receiver, so it
contributes the opposite charge for its subsequently filled residual. -/
theorem TwoAxisCondition.exists_fatChart_chargeOutlet {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (N : ℕ) :
    ∃ K : ℕ, ∀ {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region),
      A.count ≤ N → ∀ (B : HalfOpenLatticeBox 3), Disjoint region B.finsetCells →
      ∀ (v : Fin A.count) (gap : ℕ)
        (W : OrientedFatFaceFrame (A.withReceiver B) (a * M + gap) none (some v)),
      (∀ j ≠ W.frame.axis, 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl)
          (finiteRegionCharge P region) gap,
        FiniteRegionTiling P T.region ∧
        (∀ w ≠ v, Disjoint (A.cell w).finsetCells T.region) ∧
        finiteRegionCharge P (region \ T.region) = 0 ∧
        finiteRegionCharge P ((A.cell v).finsetCells ∩ T.region) = finiteRegionCharge P region ∧
        finiteRegionCharge P (B.finsetCells ∩ T.region) = -finiteRegionCharge P region := by
  let C := boundedChargeSumCatalogue (boxChargeCatalogueThree P M) N
  obtain ⟨K, make⟩ := hP.exists_uniform_directedFacePackets M a hMpos ha haM hM C
  refine ⟨K, fun {fat region} A hN B hB v gap W hWidth => ?_⟩
  let V := W.trim (a * M) gap le_rfl
  have hV : ∀ j ≠ V.frame.axis,
      ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ V.frame.box.upper j - V.frame.box.lower j := by
    intro j hj
    change j ≠ W.frame.axis at hj
    change _ ≤ (W.frame.trim (a * M) gap le_rfl).box.upper j -
      (W.frame.trim (a * M) gap le_rfl).box.lower j
    rw [W.frame.trim_tangent_width (a * M) gap le_rfl hj]
    have h := hWidth j hj
    omega
  obtain ⟨T⟩ := make (A.withReceiver B) V (finiteRegionCharge P region)
    (A.charge_mem_boundedCatalogue hP M hMpos hM hN) gap hV
  have hSub : T.region ⊆ B.finsetCells ∪ (A.cell v).finsetCells := T.incident
  have hTrim : ∀ w ≠ v, Disjoint (A.cell w).finsetCells T.region := by
    intro w hw
    apply Finset.disjoint_left.mpr
    intro x hx hxT
    rcases Finset.mem_union.mp (hSub hxT) with hxB | hxV
    · exact Finset.disjoint_left.mp hB (A.cell_subset w hx) hxB
    · exact Set.disjoint_left.mp (A.disjoint hw) (((A.cell w).mem_finsetCells_iff x).mp hx)
        (((A.cell v).mem_finsetCells_iff x).mp hxV)
  have hEq : region ∩ T.region = (A.cell v).finsetCells ∩ T.region := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hx, hxT⟩
      rcases Finset.mem_union.mp (hSub hxT) with hb | hv
      · exact False.elim (Finset.disjoint_left.mp hB hx hb)
      · exact ⟨hv, hxT⟩
    · rintro ⟨hx, hxT⟩
      exact ⟨A.cell_subset v hx, hxT⟩
  have hZero : finiteRegionCharge P (region \ T.region) = 0 := by
    rw [show region \ T.region = region \ (region ∩ T.region) by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto]
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_left, hEq]
    change finiteRegionCharge P region - finiteRegionCharge P
      ((A.withReceiver B (some v)).finsetCells ∩ T.region) = 0
    exact sub_eq_zero.mpr T.targetCharge.symm
  exact ⟨T, T.positive, hTrim, hZero, T.targetCharge, T.sourceCharge⟩

private def OrientedFatFaceFrame.withReceiver {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (B : HalfOpenLatticeBox 3) {D : ℕ}
    {v w : Fin A.count} (W : OrientedFatFaceFrame A.cell D v w) :
    OrientedFatFaceFrame (A.withReceiver B) D (some v) (some w) where
  frame := { W.frame with
    lowerCell := some W.frame.lowerCell
    upperCell := some W.frame.upperCell }
  incident := W.incident.imp (fun h => ⟨congrArg some h.1, congrArg some h.2⟩)
    (fun h => ⟨congrArg some h.1, congrArg some h.2⟩)

/-- Fill a connected bounded native patch while sending its own charge
through one actual interface into a receiver. All required widths are
chosen from the local count, regardless of how many patches are used. -/
theorem TwoAxisCondition.exists_filledFatChart_chargeOutlet_withFloors {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 → ∀ N : ℕ, ∃ K : ℕ,
      ∀ gapFloor : ℕ, ∃ gap fat : ℕ, gapFloor ≤ gap ∧ 0 < fat ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region), A.count ≤ N →
      ∀ (B : HalfOpenLatticeBox 3), Disjoint region B.finsetCells →
      (∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) →
      ∀ (v : Fin A.count) (W : OrientedFatFaceFrame (A.withReceiver B) (a * M + gap) none (some v)),
      (∀ j ≠ W.frame.axis, 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl)
          (finiteRegionCharge P region) gap,
        FiniteRegionTiling P (region \ T.region) ∧
        FiniteRegionTiling P T.region ∧
        finiteRegionCharge P (B.finsetCells ∩ T.region) = -finiteRegionCharge P region := by
  classical
  obtain ⟨D, hD, solve⟩ := hP.exists_routedFatComplex_physicalHole_fill_three_withFloors
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMin, ?_⟩
  intro a hMinA haM N
  have ha : 0 < a := hMin.trans_le hMinA
  obtain ⟨K, place⟩ := hP.exists_fatChart_chargeOutlet M a M.pos ha haM hM N
  let C := boxChargeCatalogueThree P M
  let Csum := boundedChargeSumCatalogue C N
  let values := C ∪ (C ×ˢ Csum).image (fun t => t.1 - t.2)
  refine ⟨K, fun gapFloor => ?_⟩
  obtain ⟨J, gap, room, hGapFloor, solve⟩ := solve a hMinA haM N K (2 * (a * M)) values gapFloor
  let depth := a * M + gap
  let span := 2 * gap + J * (a * M + M + gap)
  let fat := room + 2 * depth + span + 1
  have hFat : 0 < fat := by dsimp [fat]; omega
  have hDepth : 0 < depth := (Nat.mul_pos ha M.pos).trans_le (Nat.le_add_right _ _)
  have hD₂ : 2 * (depth : ℤ) ≤ fat := by dsimp [fat]; omega
  have hRoom : (room : ℤ) ≤ fat := by dsimp [fat]; omega
  refine ⟨gap, fat, hGapFloor, hFat, fun {region} A hN B hB hBwidth v W hWindow => ?_⟩
  obtain ⟨T, hTpositive, hout, hZero, hIncoming, hOutgoing⟩ := place A hN B hB v gap W hWindow
  let candidate : RoutedFragmentHoles.Family (E := Unit) P (A.withReceiver B) M a K gap :=
    { source := fun _ => none
      target := fun _ => some v
      outer := fun _ => W
      charge := fun _ => finiteRegionCharge P region
      packet := fun _ => T }
  let old (w : Fin A.count) := candidate.indices (some w)
  let H (w : Fin A.count) := candidate.box (some w)
  have hMem (w : Fin A.count) (p : candidate.Index) : p ∈ old w ↔ w = v := by
    rw [candidate.mem_indices]
    change (some w = W.frame.lowerCell ∨ some w = W.frame.upperCell) ↔ w = v
    rw [W.key_pair]
    simp
  have hHole (w : Fin A.count) :
      (old w).biUnion (fun p => (H w p).finsetCells) = (A.cell w).finsetCells ∩ T.region := by
    by_cases hw : w = v
    · subst w
      have hLoc := candidate.literal (some v) () ((W.key_pair (some v)).mpr (Or.inr rfl))
      change (A.cell v).finsetCells ∩ T.region =
        Finset.univ.biUnion (fun j => (H v ⟨(), j⟩).finsetCells) at hLoc
      rw [hLoc]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e, j⟩, _, hx⟩
        cases e
        exact ⟨j, hx⟩
      · rintro ⟨j, hx⟩
        exact ⟨⟨(), j⟩, (hMem _ _).mpr rfl, hx⟩
    · have hempty : old w = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun p hp => hw ((hMem w p).mp hp))
      rw [hempty, Finset.disjoint_iff_inter_eq_empty.mp (hout w hw)]
      simp
  have hAll : (Finset.univ.biUnion (fun w =>
      (A.cell w).finsetCells \ (old w).biUnion (fun p => (H w p).finsetCells))) = region \ T.region := by
    ext x
    have hm : x ∈ region ↔ ∃ w, x ∈ (A.cell w).finsetCells := by
      constructor
      · intro hx
        obtain ⟨w, _, h⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hx)
        exact ⟨w, h⟩
      · rintro ⟨w, hx⟩
        exact A.cell_subset w hx
    simp only [hHole, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_inter]
    rw [hm]
    constructor
    · rintro ⟨w, hx, hn⟩
      exact ⟨⟨w, hx⟩, fun hT => hn ⟨hx, hT⟩⟩
    · rintro ⟨⟨w, hx⟩, hn⟩
      exact ⟨w, hx, fun ht => hn ht.2⟩
  let adj (u w : Fin A.count) := FatRectangularFaceAdjacent fat (A.cell u) (A.cell w)
  have hAdjacent (u w : Fin A.count) (h : adj u w) :=
    exists_orientedFatFaceFrame_of_contact A.cell depth fat h (fun j =>
      ⟨(by omega : (depth : ℤ) ≤ fat) |>.trans (A.width u j),
        (by omega : (depth : ℤ) ≤ fat) |>.trans (A.width w j)⟩)
  let Inner (u w : Fin A.count) (_ : u < w) (h : adj u w) := (hAdjacent u w h).choose
  have hDisj : Pairwise (fun u w => Disjoint ((A.withReceiver B) u).cells ((A.withReceiver B) w).cells) := by
    intro p q hpq
    cases p with
    | none =>
      cases q with
      | none => exact (hpq rfl).elim
      | some w =>
        apply Set.disjoint_left.mpr
        intro x hxB hxW
        exact Finset.disjoint_left.mp hB
          (A.cell_subset w (((A.cell w).mem_finsetCells_iff x).mpr hxW)) ((B.mem_finsetCells_iff x).mpr hxB)
    | some u =>
      cases q with
      | none =>
        apply Set.disjoint_left.mpr
        intro x hxU hxB
        exact Finset.disjoint_left.mp hB
          (A.cell_subset u (((A.cell u).mem_finsetCells_iff x).mpr hxU)) ((B.mem_finsetCells_iff x).mpr hxB)
      | some w => exact A.disjoint (fun h => hpq (congrArg some h))
  have hFrameDisj (u w : Fin A.count) (hu : u < w) (hw : adj u w) :
      Disjoint (Inner u w hu hw).frame.box.finsetCells T.region := by
    let F := (Inner u w hu hw).withReceiver A B
    have hg : ∀ k j, 2 * (depth : ℤ) ≤ (A.withReceiver B k).upper j - (A.withReceiver B k).lower j := by
      intro k j
      cases k with
      | none => exact hD₂.trans (hBwidth j)
      | some k => exact hD₂.trans (A.width k j)
    have hDF : Disjoint F.frame.box.cells W.frame.box.cells := by
      apply F.frame.disjoint_of_ne_key W.frame hDepth hg hDisj
      intro eqKey
      have hl := congrArg Prod.fst eqKey
      have hr := congrArg (fun k => k.2.1) eqKey
      change F.frame.lowerCell = W.frame.lowerCell at hl
      change F.frame.upperCell = W.frame.upperCell at hr
      rcases W.incident with h | h
      · rw [h.1] at hl
        change some (Inner u w hu hw).frame.lowerCell = none at hl
        cases hl
      · rw [h.2] at hr
        change some (Inner u w hu hw).frame.upperCell = none at hr
        cases hr
    apply Finset.disjoint_left.mpr
    intro x hx ht
    exact Set.disjoint_left.mp hDF (((F.frame.box).mem_finsetCells_iff x).mp hx)
      ((W.frame.box.mem_finsetCells_iff x).mp ((RoutedFragmentHoles.trim_box_subset W) (T.inside ht)))
  have hCharge (w : Fin A.count) :
      finiteRegionCharge P ((A.cell w).finsetCells \
        (old w).biUnion (fun p => (H w p).finsetCells)) ∈ values := by
    have hc : finiteRegionCharge P (A.cell w).finsetCells ∈ C :=
      hP.latticeBoxCharge_mem_catalogue_three M M.pos hM (A.cell w)
    rw [hHole]
    by_cases hw : w = v
    · subst w
      rw [finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_left, hIncoming]
      exact Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨(finiteRegionCharge P (A.cell v).finsetCells, finiteRegionCharge P region),
          Finset.mem_product.mpr ⟨hc, A.charge_mem_boundedCatalogue hP M M.pos hM hN⟩, rfl⟩
    · rw [Finset.disjoint_iff_inter_eq_empty.mp (hout w hw), Finset.sdiff_empty]
      exact Finset.mem_union_left _ hc
  have hOuters : Pairwise (fun e f : Unit =>
      Disjoint (candidate.outer e).frame.box.cells (candidate.outer f).frame.box.cells) := by
    intro e f h
    exact (h (Subsingleton.elim e f)).elim
  have hTiling := solve A.cell old H (by simpa only [Fintype.card_fin] using hN) A.disjoint
    (fun w j => hRoom.trans (A.width w j))
    (fun w => by simpa using candidate.count_le (some w))
    (fun w p hp => candidate.box_nested ha (some w) p hp)
    (fun w p _ j => ⟨(Int.ofNat_le.mpr hMinA).trans (candidate.thickness (some w) p j).1,
      by exact_mod_cast (candidate.thickness (some w) p j).2.1⟩)
    (fun w p hp j => candidate.boundary_clearance ha (some w) p hp j)
    (fun w => candidate.separated ha hOuters (some w)) adj A.root
    (fun _ _ h => fatRectangularFaceAdjacent_symm fat h) A.connected hCharge (hAll.symm ▸ hZero) Inner
    (fun u w hu h j hj => by
      have he : (span : ℤ) ≤ (fat : ℤ) - 2 * (depth : ℤ) := by
        dsimp only [fat]
        push_cast
        omega
      have hf := he.trans ((hAdjacent u w h).choose_spec j hj)
      simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hf)
    (fun u w hu h => (hFrameDisj u w hu h).mono_right (Finset.union_subset
      (by rw [hHole]; exact Finset.inter_subset_right)
      (by rw [hHole]; exact Finset.inter_subset_right)))
  exact ⟨T, hAll ▸ hTiling, hTpositive, hOutgoing⟩

/-- The outlet with a default phase-one scale and local gap. -/
theorem TwoAxisCondition.exists_filledFatChart_chargeOutlet {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ N : ℕ, ∃ a K gap fat : ℕ, 0 < fat ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region), A.count ≤ N →
      ∀ (B : HalfOpenLatticeBox 3), Disjoint region B.finsetCells →
      (∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) →
      ∀ (v : Fin A.count) (W : OrientedFatFaceFrame (A.withReceiver B) (a * M + gap) none (some v)),
      (∀ j ≠ W.frame.axis, 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl)
          (finiteRegionCharge P region) gap,
        FiniteRegionTiling P (region \ T.region) ∧
        FiniteRegionTiling P T.region ∧
        finiteRegionCharge P (B.finsetCells ∩ T.region) = -finiteRegionCharge P region := by
  obtain ⟨D, hD, solve⟩ := hP.exists_filledFatChart_chargeOutlet_withFloors
  refine ⟨D, hD, fun M hM hDM N => ?_⟩
  obtain ⟨minimum, _, fill⟩ := solve M hM hDM
  let a := (minimum + 1) * (M : ℕ) + 1
  have hM' : 1 ≤ (M : ℕ) := M.pos
  have hA : minimum ≤ a := by
    have h := Nat.mul_le_mul_left (minimum + 1) hM'
    simp only [Nat.mul_one] at h
    dsimp [a]
    omega
  have hPhase : Nat.ModEq (M : ℕ) a 1 := by simp [Nat.ModEq, a, Nat.add_mod]
  obtain ⟨K, fill⟩ := fill a hA hPhase N
  obtain ⟨gap, fat, _, hFat, fill⟩ := fill 0
  exact ⟨a, K, gap, fat, hFat, fill⟩
end ContinuousRectangleTilings
