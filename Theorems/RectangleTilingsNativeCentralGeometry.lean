import Theorems.RectangleTilingsNativeRegularEndpoints
import Theorems.RectangleTilingsNativeOnlyExterior
import Theorems.RectangleTilingsWholeFingerCapReadback
import Theorems.RectangleTilingsPhaseStationaryCells

/-! The actual native-only central obstacle catalogue has uniformly many regular endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

def nativePrimitiveBox {κ : Type} (mesh : ℕ) (room : κ → HalfOpenLatticeBox 3)
    (q : κ → Site 2) (y : κ → ℤ) (v : κ × TerminalEscapePartition.Index) : HalfOpenLatticeBox 3 :=
  tailPrismBox (nativeRoomStart room v.1) (nativeRoomHeight room v.1)
    (TerminalEscapePartition.primitive mesh (nativeRoomBase room v.1) (q v.1) (y v.1) v.2)

theorem nativePrimitiveBoxes_cover {κ : Type} [Fintype κ]
    (mesh : ℕ) (room : κ → HalfOpenLatticeBox 3) (q : κ → Site 2) (y : κ → ℤ)
    (hOrder : ∀ i j, (nativeRoomBase room i).lower j ≤ (nativeRoomBase room i).upper j)
    (hX : ∀ i, (nativeRoomBase room i).upper 0 ≤ q i 0 ∨ q i 0 + (mesh : ℤ) ≤ (nativeRoomBase room i).lower 0) :
    (Finset.univ.biUnion fun v : κ × TerminalEscapePartition.Index => (nativePrimitiveBox mesh room q y v).finsetCells) =
      Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨⟨i, p⟩, _, hu⟩ := Finset.mem_biUnion.mp hu
    rw [nativePrimitiveBox, ← tailPrismCells_box] at hu
    obtain ⟨hl, hh, ht⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, ?_⟩⟩
    rw [← TerminalEscapePartition.primitive_cover mesh (nativeRoomBase room i) (q i) (y i) (hOrder i) (hX i)]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ht⟩
  · intro hu
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hl, hh, ht⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    rw [← TerminalEscapePartition.primitive_cover mesh (nativeRoomBase room i) (q i) (y i) (hOrder i) (hX i)] at ht
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ht
    apply Finset.mem_biUnion.mpr
    refine ⟨(i, p), Finset.mem_univ _, ?_⟩
    rw [nativePrimitiveBox, ← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hp⟩

theorem RawWholeFingerGeometry.clipped_native_primitive_regularEndpoints {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    (hMargin : (mesh : ℕ) ≤ margin)
    (hUpper : ∀ i, y i + 2 * (mesh : ℤ) ≤ ambient.upper 2)
    (lower upper : κ → ℕ)
    (hCuts : ∀ i, lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
      max lo ((room i).lower 0) = regularIntervalCut lo (hi - lo).toNat mesh (lower i) ∧
      min hi ((room i).upper 0) = regularIntervalCut lo (hi - lo).toNat mesh (upper i))
    (v : κ × TerminalEscapePartition.Index) :
    HasRegularEndpoints (ambient.axisSlab 0 lo hi) mesh
      (phaseNormalClip (nativePrimitiveBox mesh room q y v) 0 lo hi) := by
  have hP := S.native_primitives_regularEndpoints G.lateralEndpoints hMargin hUpper v.1 v.2
  have hLow : (nativePrimitiveBox mesh room q y v).lower 0 = (room v.1).lower 0 := rfl
  have hHigh : (nativePrimitiveBox mesh room q y v).upper 0 = (room v.1).upper 0 := by
    change nativeRoomStart room v.1 + (nativeRoomHeight room v.1 : ℤ) = (room v.1).upper 0
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    omega
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · obtain ⟨hl, hu, hL, hU⟩ := hCuts v.1
    refine ⟨lower v.1, ?_, upper v.1, ?_, ?_, ?_⟩
    · simpa only [regularBoxWidth, HalfOpenLatticeBox.axisSlab, Function.update_self] using hl
    · simpa only [regularBoxWidth, HalfOpenLatticeBox.axisSlab, Function.update_self] using hu
    · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_self, hLow, regularBoxWidth] using hL
    · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_self, hHigh, regularBoxWidth] using hU
  · obtain ⟨l, hl, r, hr, hL, hU⟩ := hP k
    refine ⟨l, ?_, r, ?_, ?_, ?_⟩
    · simpa [regularBoxWidth, HalfOpenLatticeBox.axisSlab, RodPrivateColumns.transverse] using hl
    · simpa [regularBoxWidth, HalfOpenLatticeBox.axisSlab, RodPrivateColumns.transverse] using hr
    · simpa [nativePrimitiveBox, phaseNormalClip, tailPrismBox, HalfOpenLatticeBox.axisSlab, RodPrivateColumns.transverse] using hL
    · simpa [nativePrimitiveBox, phaseNormalClip, tailPrismBox, HalfOpenLatticeBox.axisSlab, RodPrivateColumns.transverse] using hU

end ContinuousRectangleTilings
