import Theorems.RectangleTilingsWholeWrapperBoundarySlices
import Theorems.RectangleTilingsCapFootprintStability
import Theorems.RectangleTilingsBoundaryFootprintSources

/-! Exact raw cap readback with the whole private wrapper and every protected rod or target box. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S

theorem RawWholeFingerGeometry.mem_protected_arena_cap_boundary
    {τ : Type*} (I : Finset τ) (foreign : τ → HalfOpenLatticeBox 3)
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi)
    (hMargin : 0 < margin)
    (hWidth : ∀ i ∈ I, ((capDepth + 1 : ℕ) : ℤ) ≤ (foreign i).upper 0 - (foreign i).lower 0)
    (hLower : ∀ i ∈ I, (foreign i).lower 0 = ambient.lower 0 ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ (foreign i).lower 0 - ambient.lower 0)
    (hUpper : ∀ i ∈ I, (foreign i).upper 0 = ambient.upper 0 ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ ambient.upper 0 - (foreign i).upper 0)
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (reflected : Bool) (u : Site 3)
    (hLo : (if reflected then hi else ambient.lower 0) ≤ u 0)
    (hHi : u 0 < (if reflected then ambient.upper 0 else lo)) :
    let arena := PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY
    u ∈ arena ∪ I.biUnion (fun i => (foreign i).finsetCells) ↔
      Function.update u 0 (if reflected then hi - 1 else lo) ∈
        arena ∪ I.biUnion (fun i => (foreign i).finsetCells) := by
  classical
  intro arena
  simp only [Finset.mem_union]
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hLo hHi ⊢
  · exact or_congr (G.mem_arena_lower_boundary S hStrictLo hMargin u hLo hHi)
      (mem_boxFamily_lowerCap_update I ambient foreign 0 capDepth lo hWidth hLower hCapLo u hLo hHi)
  · exact or_congr (G.mem_arena_upper_boundary S hStrictHi hMargin u hLo hHi)
      (mem_boxFamily_upperCap_update I ambient foreign 0 capDepth hi hWidth hUpper hCapHi u hLo hHi)

theorem RawWholeFingerGeometry.cap_sources_of_protectedCentralExterior
    {τ : Type*} (I : Finset τ) (foreign : τ → HalfOpenLatticeBox 3)
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi)
    (hMargin : 0 < margin) (hSpan : lo < hi)
    (hWidth : ∀ i ∈ I, ((capDepth + 1 : ℕ) : ℤ) ≤ (foreign i).upper 0 - (foreign i).lower 0)
    (hLower : ∀ i ∈ I, (foreign i).lower 0 = ambient.lower 0 ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ (foreign i).lower 0 - ambient.lower 0)
    (hUpper : ∀ i ∈ I, (foreign i).upper 0 = ambient.upper 0 ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ ambient.upper 0 - (foreign i).upper 0)
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (reflected : Bool) (oldHeight buffer wing capHeight : ℕ)
    (hTotal : ((oldHeight + buffer + capHeight : ℕ) : ℤ) =
      if reflected then ambient.upper 0 - hi else lo - ambient.lower 0)
    {fat : ℤ} (hFat : 0 < fat) :
    let arena := PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY
    let blocked := arena ∪ I.biUnion (fun i => (foreign i).finsetCells)
    ∀ A : ExteriorFatChart fat ((ambient.axisSlab 0 lo hi).finsetCells \ blocked),
      boundaryFullCaps A (ambient.axisSlab 0 lo hi) 0 reflected oldHeight buffer wing capHeight =
        (ambient.axisSlab 0 (if reflected then hi else ambient.lower 0)
          (if reflected then ambient.upper 0 else lo)).finsetCells \ blocked := by
  intro arena blocked A
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hTotal ⊢
  · apply ExteriorFatChart.boundaryFullCaps_lower_eq_raw ambient lo hi blocked hSpan oldHeight buffer wing capHeight hTotal A hFat
    intro u hl hh
    exact G.mem_protected_arena_cap_boundary S I foreign hStrictLo hStrictHi hMargin hWidth hLower hUpper
      hCapLo hCapHi false u hl hh
  · apply ExteriorFatChart.boundaryFullCaps_upper_eq_raw ambient lo hi blocked hSpan oldHeight buffer wing capHeight hTotal A hFat
    intro u hl hh
    exact G.mem_protected_arena_cap_boundary S I foreign hStrictLo hStrictHi hMargin hWidth hLower hUpper
      hCapLo hCapHi true u hl hh

end ContinuousRectangleTilings
