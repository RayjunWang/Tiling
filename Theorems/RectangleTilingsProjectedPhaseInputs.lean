import Theorems.RectangleTilingsProjectedCapBandScales
import Theorems.RectangleTilingsPositiveSpinePhysicalReadback
import Theorems.RectangleTilingsMixedPhaseCapReserve

/-! The raw projected inputs to a literal phase slot. The marked
continuing subfamily stays fixed while native and cap cells are selected. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

variable {κ ι : Type} [Fintype κ]

structure ProjectedPhaseInputs (A : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (J I : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (normal helper : ι → Fin 3)
    (lo hi : ℤ) (grid : Site 3) (M fine minimum physicalBound rodBound earlyGap : ℕ)
    (guard transverseSize normalSize : ℤ) : Prop where
  ambientOrder : ∀ j, A.lower j ≤ A.upper j
  lower : A.lower 0 ≤ lo
  upper : hi ≤ A.upper 0
  phase : hi ≡ lo [ZMOD (M : ℤ)]
  normalRoom : normalSize ≤ hi - lo
  transverseRoom : ∀ j : Fin 2, transverseSize ≤ A.upper j.succ - A.lower j.succ
  rawNest : ∀ i, (raw i).IsNestedIn A
  rawSize : ∀ i j, (minimum : ℤ) ≤ (raw i).upper j - (raw i).lower j ∧
    (raw i).upper j - (raw i).lower j ≤ (physicalBound : ℤ)
  rawWalls : ∀ i j, ((raw i).lower j = A.lower j ∨ guard ≤ (raw i).lower j - A.lower j) ∧
    ((raw i).upper j = A.upper j ∨ guard ≤ A.upper j - (raw i).upper j)
  rawPair : Pairwise fun i k => (raw i).SeparatedBy (raw k) guard
  rawForeign : ∀ i r, r ∈ J → (raw i).SeparatedBy (foreign r) guard
  foreignNest : ∀ r ∈ J, (foreign r).IsNestedIn A
  foreignWidth : ∀ r ∈ J, ∀ j ≠ normal r, (foreign r).upper j - (foreign r).lower j ≤ (rodBound : ℤ)
  foreignWalls : ∀ r ∈ J, ∀ j ≠ normal r,
    A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (foreign r).lower j ∧
    (foreign r).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j
  continuingSub : I ⊆ J
  continuingPeriod : ∀ r ∈ I, helper r ≠ 0 ∧ (M : ℤ) ∣ (foreign r).upper (helper r) - (foreign r).lower (helper r)
  continuingPair : (I : Set ι).PairwiseDisjoint fun r => (foreign r).finsetCells
  continuingCuts : ∀ r ∈ I, ∀ j : Fin 2,
    (foreign r).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine ∧
    (foreign r).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine
  continuingCap : ∀ r ∈ I,
    (((foreign r).upper 0 ≤ A.lower 0 ∨ lo ≤ (foreign r).lower 0) ∨
      (foreign r).lower 0 ≤ A.lower 0 ∧ lo ≤ (foreign r).upper 0) ∧
    (((foreign r).upper 0 ≤ hi ∨ A.upper 0 ≤ (foreign r).lower 0) ∨
      (foreign r).lower 0 ≤ hi ∧ A.upper 0 ≤ (foreign r).upper 0)

namespace ProjectedPhaseInputs

variable {A : HalfOpenLatticeBox 3} {raw : κ → HalfOpenLatticeBox 3}
  {J I : Finset ι} {foreign : ι → HalfOpenLatticeBox 3} {normal helper : ι → Fin 3}
  {lo hi : ℤ} {grid : Site 3} {M fine minimum physicalBound rodBound earlyGap : ℕ}
  {g transverseSize normalSize : ℤ}

theorem registered_raw_width
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      g transverseSize normalSize) :
    let K := J.disjSum (Finset.univ : Finset κ)
    let R := Sum.elim foreign raw
    let axis : ι ⊕ κ → Fin 3 := Sum.elim normal (fun _ => 0)
    ∀ k ∈ K, ∀ j, j ≠ axis k → (R k).upper j - (R k).lower j ≤ ((max physicalBound rodBound : ℕ) : ℤ) := by
  intro K R axis k hk j hj
  cases k with
  | inl k =>
    exact (X.foreignWidth k (Finset.inl_mem_disjSum.mp hk) j hj).trans
      (Int.ofNat_le.mpr (le_max_right _ _))
  | inr k =>
    exact (X.rawSize k j).2.trans (Int.ofNat_le.mpr (le_max_left _ _))

theorem registered_raw_separated
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      g transverseSize normalSize) :
    let K := J.disjSum (Finset.univ : Finset κ)
    let R := Sum.elim foreign raw
    ∀ i k, k ∈ K → k ≠ Sum.inr i → (raw i).SeparatedBy (R k) g := by
  intro K R i k hk hne
  cases k with
  | inl k => exact X.rawForeign i k (Finset.inl_mem_disjSum.mp hk)
  | inr k => exact X.rawPair (fun h => hne (congrArg Sum.inr h.symm))

theorem reserve_for_native {native : κ → HalfOpenLatticeBox 3} (B : HalfOpenLatticeBox 2) (hFine : 0 < fine)
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      g transverseSize normalSize)
    (hNear : ∀ j : Fin 2, B.lower j - A.lower j.succ < ((2 * fine : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j < ((2 * fine : ℕ) : ℤ))
    (hNest : ∀ i, (native i).IsNestedIn A)
    (hWidth : ∀ i (j : Fin 2), ((3 * fine : ℕ) : ℤ) ≤ (native i).upper j.succ - (native i).lower j.succ)
    (hWall : ∀ i (j : Fin 2),
      ((native i).lower j.succ = A.lower j.succ ∨ ((3 * fine : ℕ) : ℤ) ≤ (native i).lower j.succ - A.lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ ((3 * fine : ℕ) : ℤ) ≤ A.upper j.succ - (native i).upper j.succ))
    (hGrid : ∀ i (j : Fin 2),
      (native i).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine ∧
      (native i).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine)
    (hCap : ∀ i,
      (((native i).upper 0 ≤ A.lower 0 ∨ lo ≤ (native i).lower 0) ∨
        (native i).lower 0 ≤ A.lower 0 ∧ lo ≤ (native i).upper 0) ∧
      (((native i).upper 0 ≤ hi ∨ A.upper 0 ≤ (native i).lower 0) ∨
        (native i).lower 0 ≤ hi ∧ A.upper 0 ≤ (native i).upper 0)) :
    let H := (Finset.univ : Finset κ).disjSum I
    let R := Sum.elim native foreign
    let cap := fun b => inwardCapPrism (phaseCapSideCut lo hi b) (phaseCapSideDepth A lo hi b) (!b) (tailLatticeBox A)
    (∀ b : Bool, ∀ i ∈ H, ((R i).upper 0 ≤ (cap b).lower 0 ∨ (cap b).upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ (cap b).lower 0 ∧ (cap b).upper 0 ≤ (R i).upper 0) ∧
    (∀ b : Bool, ∀ i ∈ H, (R i).lower 0 ≤ (cap b).lower 0 → (cap b).upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts (tailLatticeBox A) B (fun j => grid j.succ) fine j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts (tailLatticeBox A) B (fun j => grid j.succ) fine j) ∧
    H.biUnion (fun i => (R i).finsetCells) =
      (I.biUnion fun i => (foreign i).finsetCells) ∪ Finset.univ.biUnion (fun i => (native i).finsetCells) := by
  have hG (r : ι) (hr : r ∈ I) (j : Fin 3) (hj : j ≠ normal r) :
      A.lower j + ((3 * fine : ℕ) : ℤ) ≤ (foreign r).lower j ∧
        (foreign r).upper j + ((3 * fine : ℕ) : ℤ) ≤ A.upper j := by
    have hh := X.foreignWalls r (X.continuingSub hr) j hj
    push_cast at hh ⊢
    omega
  apply mixedPhaseCapReserve_readback A B lo hi X.lower X.upper (fun j => grid j.succ) fine hFine
    native I foreign normal hNest (fun r hr => X.foreignNest r (X.continuingSub hr)) hNear hWidth hWall hG
  · intro i hi j
    cases i with
    | inl i => exact hGrid i j
    | inr i => exact X.continuingCuts i (Finset.inr_mem_disjSum.mp hi) j
  · intro i hi
    cases i with
    | inl i => exact hCap i
    | inr i => exact X.continuingCap i (Finset.inr_mem_disjSum.mp hi)

end ProjectedPhaseInputs

end ContinuousRectangleTilings

