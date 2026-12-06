import Theorems.RectangleTilingsFaceOutletReceiverInventory
import Theorems.RectangleTilingsPhaseCapWrapperCharge

/-! A count-independent charge outlet for an individual outer cap cell. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def ExteriorFatChart.singleBox (fat : ℤ) (C : HalfOpenLatticeBox 3)
    (hWide : ∀ j, fat ≤ C.upper j - C.lower j) : ExteriorFatChart fat C.finsetCells where
  count := 1
  cell := fun _ => C
  root := 0
  cover := by ext x; simp
  disjoint := by
    intro v w h
    exact (h (Subsingleton.elim v w)).elim
  width := fun _ => hWide
  connected := fun v => by
    have h : v = (0 : Fin 1) := Subsingleton.elim _ _
    subst v
    exact Relation.ReflTransGen.refl

/-- Each cap cell sends only its own bounded charge through a fat
inner face. The thickness and packet count are independent of the
number of cap cells or terminal holes in the overall processor. -/
theorem TwoAxisCondition.exists_capCell_chargeOutlet_withFloors_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K : ℕ, ∀ gapFloor : ℕ, ∃ gap depth aperture : ℕ, gapFloor ≤ gap ∧ 0 < depth ∧
    ∀ (cap receiver : HalfOpenLatticeBox 3)
      (hCap : ∀ j, (depth : ℤ) ≤ cap.upper j - cap.lower j)
      (hReceiver : ∀ j, (depth : ℤ) ≤ receiver.upper j - receiver.lower j),
      Disjoint cap.finsetCells receiver.finsetCells →
      FatRectangularFaceAdjacent (aperture : ℤ) receiver cap →
      ∃ count ≤ K, ∃ port : Fin count → HalfOpenLatticeBox 3,
        let packet := (Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells
        packet ⊆ cap.finsetCells ∪ receiver.finsetCells ∧
        Pairwise (fun p q => (port p).SeparatedBy (port q) (gap : ℤ)) ∧
        (∀ p j, (a : ℤ) ≤ (port p).upper j - (port p).lower j ∧
          (port p).upper j - (port p).lower j ≤ 2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        FiniteRegionTiling P (cap.finsetCells \ packet) ∧ FiniteRegionTiling P packet ∧
        finiteRegionCharge P (receiver.finsetCells ∩ packet) = -finiteRegionCharge P cap.finsetCells ∧
        ∃ H : Fin count → HalfOpenLatticeBox 3,
          (Finset.univ.biUnion fun p => (H p).finsetCells) = receiver.finsetCells ∩ packet ∧
          (∀ p, (H p).IsNestedIn receiver) ∧
          (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
            (H p).upper j - (H p).lower j ≤ 2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
          (∀ p j, ((H p).lower j = receiver.lower j ∨ (gap : ℤ) ≤ (H p).lower j - receiver.lower j) ∧
            ((H p).upper j = receiver.upper j ∨ (gap : ℤ) ≤ receiver.upper j - (H p).upper j)) ∧
          (Pairwise fun p q => (H p).SeparatedBy (H q) (gap : ℤ)) := by
  obtain ⟨D, hD, openPatch⟩ := hP.exists_filledFatChart_chargeOutlet_withFloors
  refine ⟨D, hD, ?_⟩
  intro M hM hThreshold
  obtain ⟨minimum, hMin, place⟩ := openPatch M hM hThreshold
  refine ⟨minimum, hMin, ?_⟩
  intro a hA hPhase
  obtain ⟨K, openGap⟩ := place a hA hPhase 1
  refine ⟨K, ?_⟩
  intro gapFloor
  obtain ⟨gap, fat, hGap, hFat, fill⟩ := openGap gapFloor
  let thickness := a * (M : ℕ) + gap
  let window := 2 * gap + K * (a * (M : ℕ) + (M : ℕ) + gap)
  let depth := max fat thickness
  let aperture := 2 * thickness + window
  refine ⟨gap, depth, aperture, hGap, hFat.trans_le (le_max_left _ _), ?_⟩
  intro cap receiver hC hR hDis hFace
  have hFatDepth : (fat : ℤ) ≤ depth := Int.ofNat_le.mpr (le_max_left _ _)
  have hDepth : (thickness : ℤ) ≤ depth := Int.ofNat_le.mpr (le_max_right _ _)
  let A := ExteriorFatChart.singleBox fat cap (fun j => hFatDepth.trans (hC j))
  let v : Fin A.count := ⟨0, by change 0 < 1; decide⟩
  let box := A.withReceiver receiver
  have hAdj : FatRectangularFaceAdjacent (aperture : ℤ) (box none) (box (some v)) := hFace
  obtain ⟨W, hWide⟩ := exists_orientedFatFaceFrame_of_contact box thickness (aperture : ℤ) (u := none) (v := some v) hAdj
    (fun j => ⟨hDepth.trans (hR j), hDepth.trans (hC j)⟩)
  have hAvail (j : Fin 3) (hj : j ≠ W.frame.axis) :
      2 * (gap : ℤ) + ((K * (a * (M : ℕ) + (M : ℕ) + gap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j := by
    have h := hWide j hj
    dsimp only [aperture, window] at h
    push_cast at h
    push_cast
    omega
  have hCard : A.count ≤ 1 := le_rfl
  obtain ⟨T, hT⟩ := fill A hCard receiver hDis (fun j => hFatDepth.trans (hR j)) v W hAvail
  have hInventory := T.exists_sourceFragmentInventory W (hMin.trans_le hA)
  refine ⟨T.count, T.count_le, T.boxes, ?_, T.separated, ?_, hT.1, hT.2.1, hT.2.2, hInventory⟩
  · have h := T.incident
    change T.region ⊆ receiver.finsetCells ∪ cap.finsetCells at h
    rwa [Finset.union_comm] at h
  · exact fun p j => ⟨(T.thickness p j).1, (T.thickness p j).2.1⟩

end ContinuousRectangleTilings

