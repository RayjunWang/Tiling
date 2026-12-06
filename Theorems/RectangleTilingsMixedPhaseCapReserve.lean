import Theorems.RectangleTilingsBilateralInsetCapPartition
import Theorems.RectangleTilingsInsetPhaseCapReserveReadback

/-! The two actual phase caps see precisely the full native and continuing
reservations. The registry uses disjoint tags for the two sources. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem mixedPhaseCapReserve_readback {κ ι : Type} [Fintype κ]
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (lo hi : ℤ)
    (hLo : A.lower 0 ≤ lo) (hHi : hi ≤ A.upper 0)
    (phase : Site 2) (mesh : ℕ) (hMesh : 0 < mesh)
    (native : κ → HalfOpenLatticeBox 3) (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (own : ι → Fin 3)
    (hNative : ∀ i, (native i).IsNestedIn A)
    (hForeign : ∀ i ∈ J, (foreign i).IsNestedIn A)
    (hNear : ∀ j : Fin 2, B.lower j - A.lower j.succ < ((2 * mesh : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j < ((2 * mesh : ℕ) : ℤ))
    (hWidth : ∀ i (j : Fin 2), ((3 * mesh : ℕ) : ℤ) ≤ (native i).upper j.succ - (native i).lower j.succ)
    (hWall : ∀ i (j : Fin 2),
      ((native i).lower j.succ = A.lower j.succ ∨ ((3 * mesh : ℕ) : ℤ) ≤ (native i).lower j.succ - A.lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ ((3 * mesh : ℕ) : ℤ) ≤ A.upper j.succ - (native i).upper j.succ))
    (hGuard : ∀ i ∈ J, ∀ j ≠ own i,
      A.lower j + ((3 * mesh : ℕ) : ℤ) ≤ (foreign i).lower j ∧ (foreign i).upper j + ((3 * mesh : ℕ) : ℤ) ≤ A.upper j) :
    let I := (Finset.univ : Finset κ).disjSum J
    let R := Sum.elim native foreign
    let U := tailLatticeBox A
    let cap := fun b => inwardCapPrism (phaseCapSideCut lo hi b) (phaseCapSideDepth A lo hi b) (!b) U
    (∀ i ∈ I, ∀ j : Fin 2,
      (R i).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (phase j) mesh ∧
      (R i).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (phase j) mesh) →
    (∀ i ∈ I, (((R i).upper 0 ≤ A.lower 0 ∨ lo ≤ (R i).lower 0) ∨
        (R i).lower 0 ≤ A.lower 0 ∧ lo ≤ (R i).upper 0) ∧
      (((R i).upper 0 ≤ hi ∨ A.upper 0 ≤ (R i).lower 0) ∨
        (R i).lower 0 ≤ hi ∧ A.upper 0 ≤ (R i).upper 0)) →
    (∀ b : Bool, ∀ i ∈ I, ((R i).upper 0 ≤ (cap b).lower 0 ∨ (cap b).upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ (cap b).lower 0 ∧ (cap b).upper 0 ≤ (R i).upper 0) ∧
    (∀ b : Bool, ∀ i ∈ I, (R i).lower 0 ≤ (cap b).lower 0 → (cap b).upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts U B phase mesh j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts U B phase mesh j) ∧
    I.biUnion (fun i => (R i).finsetCells) =
      (J.biUnion fun i => (foreign i).finsetCells) ∪ Finset.univ.biUnion (fun i => (native i).finsetCells) := by
  intro I R U cap hGrid hShape
  have hCap (b : Bool) : cap b = if b then A.axisSlab 0 hi (A.upper 0) else A.axisSlab 0 (A.lower 0) lo :=
    phaseCapSide_box_eq_slab A lo hi hLo hHi b
  constructor
  · intro b i hiI
    rw [hCap]
    cases b
    · exact (hShape i hiI).1
    · exact (hShape i hiI).2
  constructor
  · intro b i hiI hL hU
    cases i with
    | inl i =>
      exact fullNative_mem_insetCapCuts phase mesh (fun j => hNative i j.succ) hNear (hWidth i) (hWall i)
        (hGrid (.inl i) hiI)
    | inr i =>
      have hiJ : i ∈ J := Finset.inr_mem_disjSum.mp hiI
      have hActive : (foreign i).lower 0 ≤ A.lower 0 ∨ A.upper 0 ≤ (foreign i).upper 0 := by
        rw [hCap] at hL hU
        cases b
        · exact Or.inl hL
        · exact Or.inr hU
      exact activeContinuing_mem_insetCapCuts A (foreign i) B phase mesh hMesh (own i) hActive
        (hGuard i hiJ) (fun j => (hForeign i hiJ j).2.1) hNear (hGrid (.inr i) hiI)
  · ext u
    simp only [I, R, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i | i, hi, hu⟩
      · exact Or.inr ⟨i, hu⟩
      · exact Or.inl ⟨i, Finset.inr_mem_disjSum.mp hi, hu⟩
    · rintro (⟨i, hi, hu⟩ | ⟨i, hu⟩)
      · exact ⟨.inr i, Finset.inr_mem_disjSum.mpr hi, hu⟩
      · exact ⟨.inl i, Finset.inl_mem_disjSum.mpr (Finset.mem_univ i), hu⟩

end ContinuousRectangleTilings

