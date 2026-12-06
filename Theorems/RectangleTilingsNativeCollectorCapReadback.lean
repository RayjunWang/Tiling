import Theorems.RectangleTilingsWholeCollectorCapReadback

/-! Exact cap readback for the native-only central chart and all literal foreign reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

variable {κ : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {q : κ → Site 2} {y : κ → ℤ}

include G

theorem RawWholeFingerGeometry.mem_nativeFamily_cap_boundary
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi)
    (reflected : Bool) (u : Site 3)
    (hLo : (if reflected then hi else ambient.lower 0) ≤ u 0)
    (hHi : u 0 < (if reflected then ambient.upper 0 else lo)) :
    u ∈ Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room)) ↔
    Function.update u 0 (if reflected then hi - 1 else lo) ∈
      Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
        (nativeRoomStart room) (nativeRoomHeight room)) := by
  classical
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hLo hHi ⊢
  · exact exists_congr fun i => G.mem_native_lower_boundary hStrictLo i u hLo hHi
  · exact exists_congr fun i => G.mem_native_upper_boundary hStrictHi i u hLo hHi

theorem RawWholeFingerGeometry.mem_protected_nativeFamily_cap_boundary
    {τ : Type*} (I : Finset τ) (foreign : τ → HalfOpenLatticeBox 3)
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi)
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
    let native := Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room))
    u ∈ native ∪ I.biUnion (fun i => (foreign i).finsetCells) ↔
      Function.update u 0 (if reflected then hi - 1 else lo) ∈
        native ∪ I.biUnion (fun i => (foreign i).finsetCells) := by
  classical
  intro native
  have hNative := G.mem_nativeFamily_cap_boundary (q := q) (y := y) hStrictLo hStrictHi reflected u hLo hHi
  simp only [Finset.mem_union]
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hLo hHi hNative ⊢
  · exact or_congr hNative
      (mem_boxFamily_lowerCap_update I ambient foreign 0 capDepth lo hWidth hLower hCapLo u hLo hHi)
  · exact or_congr hNative
      (mem_boxFamily_upperCap_update I ambient foreign 0 capDepth hi hWidth hUpper hCapHi u hLo hHi)

theorem RawWholeFingerGeometry.cap_sources_of_nativeCentralExterior
    {τ : Type*} (I : Finset τ) (foreign : τ → HalfOpenLatticeBox 3)
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi)
    (hSpan : lo < hi)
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
    let native := Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room))
    let blocked := native ∪ I.biUnion (fun i => (foreign i).finsetCells)
    ∀ A : ExteriorFatChart fat ((ambient.axisSlab 0 lo hi).finsetCells \ blocked),
      boundaryFullCaps A (ambient.axisSlab 0 lo hi) 0 reflected oldHeight buffer wing capHeight =
        (ambient.axisSlab 0 (if reflected then hi else ambient.lower 0)
          (if reflected then ambient.upper 0 else lo)).finsetCells \ blocked := by
  intro native blocked A
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hTotal ⊢
  · apply ExteriorFatChart.boundaryFullCaps_lower_eq_raw ambient lo hi blocked hSpan oldHeight buffer wing capHeight hTotal A hFat
    intro u hl hh
    exact G.mem_protected_nativeFamily_cap_boundary I foreign hStrictLo hStrictHi hWidth hLower hUpper
      hCapLo hCapHi false u hl hh
  · apply ExteriorFatChart.boundaryFullCaps_upper_eq_raw ambient lo hi blocked hSpan oldHeight buffer wing capHeight hTotal A hFat
    intro u hl hh
    exact G.mem_protected_nativeFamily_cap_boundary I foreign hStrictLo hStrictHi hWidth hLower hUpper
      hCapLo hCapHi true u hl hh

end ContinuousRectangleTilings
