import Theorems.RectangleTilingsNativePacketBulkJoin
import Theorems.RectangleTilingsMarkedReceiverFamilies
import Theorems.RectangleTilingsNativePacketFrameBounds

/-! The positive common projected exterior on a chart with local endpoint cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

/-- Restore the literal native exterior using the actual coarse marks.
Stationary rod annuli and removed-room shell cells may use their own
cuts. Two sources may use the same receiver when their enclosures
have the stated physical gap. -/
theorem TwoAxisCondition.exists_positiveMixedNativeProjectedClosure_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N packetBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ,
      0 < fat ∧ 0 < clearance ∧ ∀ gap : ℕ, clearance ≤ gap →
      ∀ {κ : Type} [Fintype κ]
        (base reserved : Finset (Site 3)) (R : κ → HalfOpenLatticeBox 3)
        (core : κ → Finset (Site 3)) (X : ∀ i, ExteriorReceiver Q M a K gap (R i)),
      let raw := Finset.univ.biUnion fun i => (R i).finsetCells
      let bulk := base \ (reserved ∪ raw)
      ∀ (A : ExteriorFatChart fat bulk) (mark : κ → Fin A.count),
        (∀ i, (R i).finsetCells ⊆ base \ reserved) →
        (∀ i, core i ⊆ (R i).finsetCells) →
        (Pairwise fun i j => (R i).SeparatedBy (R j) (2 * ((a * M + gap : ℕ) : ℤ))) →
        (∀ i, FiniteRegionTiling Q (((R i).finsetCells \ core i) ∪ (X i).output)) →
        A.count ≤ N → Fintype.card κ ≤ packetBound →
        (∀ i j, (R i).lower j < (R i).upper j) →
        (∀ i, let B := A.cell (mark i)
          B.lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
            (X i).receivingBox.upper (X i).axis ≤ B.upper (X i).axis) →
        (∀ i, let B := A.cell (mark i)
          ∀ j ≠ (X i).axis, B.lower j ≤ (X i).frame.frame.box.lower j ∧
            (X i).frame.frame.box.upper j ≤ B.upper j) →
        (∀ i, let B := A.cell (mark i)
          ∀ j ≠ (X i).axis, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
        (∀ i, let B := A.cell (mark i)
          if (X i).reflected then B.upper (X i).axis = (R i).lower (X i).axis
          else B.lower (X i).axis = (R i).upper (X i).axis) →
        finiteRegionCharge Q (base \ (reserved ∪ Finset.univ.biUnion core)) = 0 →
        FiniteRegionTiling Q (base \ (reserved ∪ Finset.univ.biUnion core)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveMarkedReceiverFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N packetBound hA => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N packetBound hA
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap κ _ base reserved R core X raw bulk A mark hRaw hCore hPair hLocal
    hN hCount hPos hNormal hTangent hCover hFace hZero
  have hOmit (i : κ) : Disjoint bulk (R i).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hi
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩))
  have hFrameSep (i k : κ) (hne : i ≠ k) (_ : mark i = mark k) :
      (X i).frame.frame.box.SeparatedBy (X k).frame.frame.box 0 :=
    (X i).frames_separated_of_native_gap (X k) (fun j => (hPos i j).le) (fun j => (hPos k j).le) (hPair hne)
  obtain ⟨hPackets, hPacketsPair, hBulk⟩ :=
    fill gap hGap A hN R X mark hCount hOmit hPos hNormal hTangent hCover hFace hFrameSep
  exact FiniteRegionTiling.close_nativePacketBulk (P := Q) Finset.univ base reserved
    (fun i => (R i).finsetCells) core (fun i => (X i).output)
    (fun i _ => hRaw i) (fun i _ => hCore i)
    (fun _ _ _ _ h => (hPair h).disjoint_finsetCells (by positivity))
    (fun i _ x hx => hPackets (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
    (fun _ _ _ _ h => hPacketsPair h) (fun i _ => hLocal i) hBulk hZero

end ContinuousRectangleTilings
