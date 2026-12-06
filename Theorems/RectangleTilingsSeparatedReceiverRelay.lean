import Theorems.RectangleTilingsRoutedMixedPhysicalGeometry
import Theorems.RectangleTilingsCommonTransportBlocks
import Theorems.RectangleTilingsConstructedOuterCap

/-! Transfer a bounded terminal packet to arbitrarily well separated output holes. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule RoutedFragmentHoles

/-- The receiver fills around a compact incoming packet and exports
the opposite charge in a widely separated row. Its required local
input gaps, packet count and thickness do not increase with the
requested output separation. -/
theorem TwoAxisCondition.exists_separatedReceiverRelay_afterPeriod_three_at_least {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ (catalogue : Finset (RectangleChargeRing P)) (scaleFloor : ℕ), ∃ minimum a K : ℕ,
      0 < minimum ∧ minimum ≤ a ∧ scaleFloor ≤ a ∧
      ∀ countBound widthBound : ℕ, ∃ room margin separation : ℕ,
      ∀ {ι : Type} (B cap : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ countBound → (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∃ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ p ∈ I, (H p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (widthBound : ℤ)) →
      (∀ p ∈ I, ∀ j,
        ((H p).lower j = B.lower j ∨ (margin : ℤ) ≤ (H p).lower j - B.lower j) ∧
        ((H p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (H p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (separation : ℤ)) →
      let incoming := I.biUnion fun p => (H p).finsetCells
      let q := finiteRegionCharge P incoming
      q ∈ catalogue →
      ∀ outputGap : ℕ, margin ≤ outputGap → separation ≤ outputGap →
      ∀ W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * (M : ℕ) + outputGap) false true,
      Disjoint W.frame.box.finsetCells incoming →
      (∀ j ≠ W.frame.axis, 2 * (outputGap : ℤ) + ((K * (a * (M : ℕ) + (M : ℕ) + outputGap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * (M : ℕ)) outputGap le_rfl) q outputGap,
        let output := B.finsetCells ∩ T.region
        Disjoint incoming output ∧ (incoming ∪ output) ⊆ B.finsetCells ∧
        FiniteRegionTiling P (B.finsetCells \ (incoming ∪ output)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM catalogue scaleFloor => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  obtain ⟨a, hA, ha, hPhase⟩ := exists_phaseOneScale_ge M (max minimum scaleFloor)
  obtain ⟨K, choosePacket⟩ := hP.exists_uniform_directedFacePackets_with_margin M a M.pos ha hPhase hM catalogue
  refine ⟨minimum, a, K, hMin, (le_max_left _ _).trans hA, (le_max_right _ _).trans hA,
    fun countBound widthBound => ?_⟩
  let bound := max widthBound (2 * (a * (M : ℕ)))
  obtain ⟨margin, separation, room, fill⟩ := fill (countBound + K) bound
  refine ⟨room, margin, separation, ?_⟩
  intro ι B cap I H hCount hRoom hPeriodic hNested hThickness hBoundary hSep incoming q hQ
    outputGap hMargin hSeparation W hDis hWide
  let cell (b : Bool) := if b then cap else B
  obtain ⟨T, hClear⟩ := choosePacket cell outputGap W q hQ hWide
  let F : Family (E := Unit) P cell (M : ℕ) a K outputGap :=
    ⟨fun _ => false, fun _ => true, fun _ => W, fun _ => q, fun _ => T⟩
  let index := F.allIndices I false
  let boxes := F.allBox H false
  let output := B.finsetCells ∩ T.region
  have hOrd (j : Fin 3) : B.lower j ≤ B.upper j := sub_nonneg.mp ((Int.natCast_nonneg _).trans (hRoom j))
  have hAvoid (e : Unit) (_ : false = (F.outer e).frame.lowerCell ∨ false = (F.outer e).frame.upperCell) :
      Disjoint (F.outer e).frame.box.finsetCells incoming := hDis
  have hGeom : Geometry minimum bound margin (separation : ℤ) (B.lower 0) (depth B) (footprint B) index boxes :=
    F.mixed_physical_geometry minimum widthBound margin separation hMin ((le_max_left _ _).trans hA) hMargin hSeparation
      I H false (hOrd 0) hNested hThickness hBoundary hSep
      (fun p q h => (h (Subsingleton.elim _ _)).elim) hAvoid
  have hEndpoint : false = W.frame.lowerCell ∨ false = W.frame.upperCell :=
    (W.key_pair false).mpr (Or.inl rfl)
  have hRead : (F.indices false).biUnion (fun p => (F.box false p).finsetCells) = output := by
    have h := F.literal false () hEndpoint
    change output = Finset.univ.biUnion (fun j => (F.box false ⟨(), j⟩).finsetCells) at h
    rw [h]
    ext u
    constructor
    · intro hu
      obtain ⟨⟨e, j⟩, _, hu⟩ := Finset.mem_biUnion.mp hu
      cases e
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
    · intro hu
      obtain ⟨j, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨⟨(), j⟩, (F.mem_indices false ⟨(), j⟩).mpr hEndpoint, hu⟩
  have hAll : index.biUnion (fun p => (boxes p).finsetCells) = incoming ∪ output := by
    change (F.allIndices I false).biUnion (fun p => (F.allBox H false p).finsetCells) = _
    rw [F.all_union, hRead]
  have hIn : incoming ∪ output ⊆ B.finsetCells :=
    Finset.union_subset (Finset.biUnion_subset.mpr fun p hp => (hNested p hp).finsetCells_subset) Finset.inter_subset_left
  have hOuterCells : T.region ⊆ W.frame.box.finsetCells := by
    intro u hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    apply (W.frame.box.mem_finsetCells_iff u).mpr
    intro j
    have h := ((T.boxes k).mem_finsetCells_iff u).mp hk j
    have hh := hClear k j
    omega
  have hD : Disjoint incoming output := by
    exact hDis.symm.mono_right (Finset.inter_subset_right.trans hOuterCells)
  have hC : finiteRegionCharge P output = -q := T.sourceCharge
  obtain ⟨axis, hPer⟩ := hPeriodic
  have hz : finiteRegionCharge P (B.finsetCells \ (incoming ∪ output)) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hIn,
      hP.finiteRegionCharge_periodicSide_three M hM B hOrd axis hPer,
      finiteRegionCharge_union _ _ _ hD, hC]
    change 0 - (q + -q) = 0
    simp
  have hCnt : index.card ≤ countBound + K := by
    have hh := F.all_count_le I false
    simp only [Fintype.card_unit, one_mul] at hh
    exact hh.trans (Nat.add_le_add_right hCount _)
  have hDepth : room ≤ depth B := Int.ofNat_le.mp (by rw [depth_cast B (hOrd 0)]; exact hRoom 0)
  have hBase : tailPrismCells (B.lower 0) (depth B) (footprint B).finsetCells = B.finsetCells :=
    prismCells_eq B (hOrd 0)
  have ht := fill (footprint B) index boxes (B.lower 0) (depth B) (fun j => hRoom j.succ) hDepth hCnt hGeom
    (by rw [hBase, hAll]; exact hz)
  refine ⟨T, hD, hIn, ?_⟩
  rw [hBase, hAll] at ht
  exact ht

theorem TwoAxisCondition.exists_separatedReceiverRelay_afterPeriod_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ catalogue : Finset (RectangleChargeRing P), ∃ minimum a K : ℕ, 0 < minimum ∧ minimum ≤ a ∧
      ∀ countBound widthBound : ℕ, ∃ room margin separation : ℕ,
      ∀ {ι : Type} (B cap : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ countBound → (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∃ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ p ∈ I, (H p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (widthBound : ℤ)) →
      (∀ p ∈ I, ∀ j,
        ((H p).lower j = B.lower j ∨ (margin : ℤ) ≤ (H p).lower j - B.lower j) ∧
        ((H p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (H p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (separation : ℤ)) →
      let incoming := I.biUnion fun p => (H p).finsetCells
      let q := finiteRegionCharge P incoming
      q ∈ catalogue →
      ∀ outputGap : ℕ, margin ≤ outputGap → separation ≤ outputGap →
      ∀ W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * (M : ℕ) + outputGap) false true,
      Disjoint W.frame.box.finsetCells incoming →
      (∀ j ≠ W.frame.axis, 2 * (outputGap : ℤ) + ((K * (a * (M : ℕ) + (M : ℕ) + outputGap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * (M : ℕ)) outputGap le_rfl) q outputGap,
        let output := B.finsetCells ∩ T.region
        Disjoint incoming output ∧ (incoming ∪ output) ⊆ B.finsetCells ∧
        FiniteRegionTiling P (B.finsetCells \ (incoming ∪ output)) := by
  obtain ⟨D, hD, solve⟩ := hP.exists_separatedReceiverRelay_afterPeriod_three_at_least
  refine ⟨D, hD, fun M hM hDM catalogue => ?_⟩
  obtain ⟨minimum, a, K, hMin, hA, _, solve⟩ := solve M hM hDM catalogue 0
  exact ⟨minimum, a, K, hMin, hA, solve⟩

/-- Place a relay using a fixed supplied charge catalogue. -/
theorem TwoAxisCondition.exists_separatedReceiverRelay_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (catalogue : Finset (RectangleChargeRing P)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum a K : ℕ, 0 < minimum ∧ minimum ≤ a ∧
      ∀ countBound widthBound : ℕ, ∃ room margin separation : ℕ,
      ∀ {ι : Type} (B cap : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ countBound → (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∃ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ p ∈ I, (H p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (widthBound : ℤ)) →
      (∀ p ∈ I, ∀ j,
        ((H p).lower j = B.lower j ∨ (margin : ℤ) ≤ (H p).lower j - B.lower j) ∧
        ((H p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (H p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (separation : ℤ)) →
      let incoming := I.biUnion fun p => (H p).finsetCells
      let q := finiteRegionCharge P incoming
      q ∈ catalogue →
      ∀ outputGap : ℕ, margin ≤ outputGap → separation ≤ outputGap →
      ∀ W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * (M : ℕ) + outputGap) false true,
      Disjoint W.frame.box.finsetCells incoming →
      (∀ j ≠ W.frame.axis, 2 * (outputGap : ℤ) + ((K * (a * (M : ℕ) + (M : ℕ) + outputGap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * (M : ℕ)) outputGap le_rfl) q outputGap,
        let output := B.finsetCells ∩ T.region
        Disjoint incoming output ∧ (incoming ∪ output) ⊆ B.finsetCells ∧
        FiniteRegionTiling P (B.finsetCells \ (incoming ∪ output)) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_separatedReceiverRelay_afterPeriod_three
  exact ⟨D, hD, fun M hM hDM => fill M hM hDM catalogue⟩

end ContinuousRectangleTilings
