import Theorems.RectangleTilingsNativeDepartureInventories

/-! Private collector inventories for actual one-sided prism branches.
No physical-room padding hypothesis is used at a producer interface. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open SparseDetours TerminalEscapes

def branchEnclosure {κ : Type} (mesh : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (i : κ) : HalfOpenLatticeBox 3 :=
  tailPrismBox (start i) (height i) (hull mesh (T i) (q i) (y i))

def departureColumn {κ : Type} (mesh : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (i : κ) : HalfOpenLatticeBox 3 :=
  tailPrismBox (columnStart (fun k => departure (start k) (height k) level length) level i)
    (columnHeight (fun k => departure (start k) (height k) level length) (fun _ => 0) level length i)
    (square mesh (q i))

theorem outlet_normal_fits_departure {κ : Type} {mesh : ℕ} {T : κ → HalfOpenLatticeBox 2}
    {q : κ → Site 2} {y start : κ → ℤ} {height : κ → ℕ} {level : ℤ} {length gap : ℕ}
    {P : Finset (Box 3)} {M a K packetGap : ℕ} (i : κ)
    (X : ExteriorReceiver P M a K packetGap (branchEnclosure mesh T q y start height i))
    (hHeight : 0 < height i) (hAxis : X.axis = 0)
    (hReflected : X.reflected = decide (level + (length : ℤ) ≤ start i))
    (hOutputHeight : X.height ≤ gap)
    (hCommon : level + (length : ℤ) + gap ≤ start i ∨ start i + height i + (gap : ℤ) ≤ level) :
    let C := departureColumn mesh q start height level length i
    C.lower 0 ≤ X.receivingBox.lower 0 ∧ X.receivingBox.upper 0 ≤ C.upper 0 ∧
      (if X.reflected then C.upper 0 = start i else C.lower 0 = start i + (height i : ℤ)) ∧
      (if X.reflected then X.receivingBox.upper 0 = C.upper 0 else X.receivingBox.lower 0 = C.lower 0) := by
  intro C
  have hScalar := departure_interval_fits (start i) level (height i) length gap X.height hHeight hOutputHeight hCommon
  have hLow : C.lower 0 = columnStart (fun _ : Unit => departure (start i) (height i) level length) level () := rfl
  have hHigh : C.upper 0 = columnStart (fun _ : Unit => departure (start i) (height i) level length) level () +
      columnHeight (fun _ : Unit => departure (start i) (height i) level length) (fun _ => 0) level length () := rfl
  have hRL : X.receivingBox.lower 0 = if X.reflected then start i - (X.height : ℤ) else start i + (height i : ℤ) := by
    simp [ExteriorReceiver.receivingBox, hAxis, branchEnclosure, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox]
  have hRU : X.receivingBox.upper 0 = if X.reflected then start i else start i + (height i : ℤ) + (X.height : ℤ) := by
    simp [ExteriorReceiver.receivingBox, hAxis, branchEnclosure, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hLow, hRL, hReflected]
    exact hScalar.1
  · rw [hHigh, hRU, hReflected]
    exact hScalar.2.1
  · rw [hLow, hHigh]
    have he := hScalar.2.2.1.trans hScalar.2.2.2.symm
    rw [← hReflected] at he
    cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at he ⊢ <;> exact he
  · rw [hRL, hRU, hLow, hHigh]
    have he := hScalar.2.2.1.trans hScalar.2.2.2.symm
    rw [← hReflected] at he
    cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at he ⊢ <;> exact he.symm

theorem SelectedPlacement.outlet_inventory_in_privateCollector {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (hHeight : ∀ i, 0 < height i)
    {fat : ℤ} (A : ExteriorFatChart fat
      (arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY \
        Finset.univ.biUnion (localArena mesh T q y start height))) (hFat : 0 < fat)
    (i : κ) (mark : Fin A.count)
    (hCell : A.cell mark = departureColumn mesh q start height level length i)
    {P : Finset (Box 3)} {M a K packetGap clear : ℕ}
    (X : ExteriorReceiver P M a K packetGap (branchEnclosure mesh T q y start height i)) (ha : 0 < a)
    (hAxis : X.axis = 0) (hReflected : X.reflected = decide (level + (length : ℤ) ≤ start i))
    (hOutputHeight : X.height ≤ gap) (hGap : clear ≤ packetGap)
    (hFrame : ∀ j : Fin 2, q i j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) :
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn (A.cell mark)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear mark (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  classical
  let old := tailPrismBox (start i) (height i) (square mesh (q i))
  have hFit := outlet_normal_fits_departure i X (hHeight i) hAxis hReflected hOutputHeight (S.commonNative i)
  have hFA : X.frame.frame.axis = 0 := X.frame_axis.trans hAxis
  have hOldSub : old.finsetCells ⊆ localArena mesh T q y start height i := by
    intro u hu
    rw [show old = tailPrismBox (start i) (height i) (square mesh (q i)) from rfl, ← tailPrismCells_box] at hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      piece_subset_cells mesh (T i) (q i) (y i) 2 (target_mem mesh (T i) (q i) (y i) hp)⟩
  have hOmit : Disjoint (arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY \
      Finset.univ.biUnion (localArena mesh T q y start height)) old.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu ho
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hOldSub ho⟩)
  have hOldPos (j : Fin 3) : old.lower j < old.upper j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · change start i < start i + (height i : ℤ)
      have hp := Int.natCast_pos.mpr (hHeight i)
      omega
    · change q i j < q i j + (mesh : ℤ)
      have hp := Int.natCast_pos.mpr mesh.pos
      omega
  have hClose : A.closedFace mark 0 X.reflected := by
    apply A.closedFace_of_full_obstacle hFat mark old 0 X.reflected hOmit hOldPos
    · intro j hj
      rw [hCell]
      fin_cases j
      · exact (hj rfl).elim
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    · rw [hCell]
      have hh := hFit.2.2.1
      cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> exact hh
  apply X.packet.exists_closedFaceWindowInventory X.frame ha A mark X.reflected hGap
  · change (A.cell mark).lower X.frame.frame.axis ≤ X.receivingBox.lower X.frame.frame.axis ∧
      X.receivingBox.upper X.frame.frame.axis ≤ (A.cell mark).upper X.frame.frame.axis
    rw [hFA, hCell]
    exact ⟨hFit.1, hFit.2.1⟩
  · intro j hj
    rw [hFA] at hj
    rw [hCell]
    fin_cases j
    · exact (hj rfl).elim
    · exact hFrame 0
    · exact hFrame 1
  · change X.frame.frame.level = if X.reflected then X.receivingBox.upper X.frame.frame.axis else X.receivingBox.lower X.frame.frame.axis
    rw [X.frame_level, hFA, hAxis]
    cases hb : X.reflected <;> simp [hb, ExteriorReceiver.receivingBox, hAxis, branchEnclosure,
      HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, tailPrismBox]
  · change if X.reflected then X.receivingBox.upper X.frame.frame.axis = (A.cell mark).upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis = (A.cell mark).lower X.frame.frame.axis
    rw [hFA, hCell]
    exact hFit.2.2.2
  · simpa only [hFA] using hClose
  · change X.receivingBox.lower X.frame.frame.axis < X.receivingBox.upper X.frame.frame.axis
    rw [hFA]
    have hh := Int.natCast_pos.mpr X.height_pos
    cases hb : X.reflected <;> simp [ExteriorReceiver.receivingBox, hAxis, hb,
      HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab] <;> omega

end ContinuousRectangleTilings.PrivateWrapper
