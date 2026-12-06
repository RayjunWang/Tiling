import Theorems.RectangleTilingsStraightGroupedNativeOutlets

/-! A fixed source square can escape to either lateral side. In either
direction the complete native region is its literal rectangular hull. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

def nativeBranchLower (mesh : ℕ) (p : ℤ) (backwards : Bool) : ℤ :=
  if backwards then p - 2 * (mesh : ℤ) else p

def nativeBranchUpper (mesh : ℕ) (p : ℤ) (backwards : Bool) : ℤ :=
  if backwards then p + (mesh : ℤ) else p + 3 * (mesh : ℤ)

def bidirectionalNativeTarget (mesh : ℕ) (p : Site 2) (backwards : Bool) : Site 2 :=
  ![if backwards then p 0 - 2 * (mesh : ℤ) else p 0 + 2 * (mesh : ℤ), p 1]

def bidirectionalNativeBase (mesh : ℕ) (p : Site 2) (backwards : Bool) : HalfOpenLatticeBox 2 :=
  ⟨![nativeBranchLower mesh (p 0) backwards, p 1],
    ![nativeBranchUpper mesh (p 0) backwards, p 1 + (mesh : ℤ)]⟩

def bidirectionalNativeRoom (mesh : ℕ) (p : Site 2) (backwards : Bool)
    (start : ℤ) (height : ℕ) : HalfOpenLatticeBox 3 :=
  tailPrismBox start height (bidirectionalNativeBase mesh p backwards)

theorem bidirectionalNative_hull (mesh : ℕ) (p : Site 2) (backwards : Bool) :
    hull mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) =
      bidirectionalNativeBase mesh p backwards := by
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;> cases backwards <;>
    simp [hull, square, bidirectionalNativeTarget, bidirectionalNativeBase,
      nativeBranchLower, nativeBranchUpper] <;> omega

theorem bidirectionalNative_cells (mesh : ℕ) (p : Site 2) (backwards : Bool) :
    cells mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) =
      (bidirectionalNativeBase mesh p backwards).finsetCells := by
  have hb : bridge mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) =
      bidirectionalNativeBase mesh p backwards := by
    have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;> cases backwards <;>
      simp [bridge, square, bidirectionalNativeTarget, bidirectionalNativeBase,
        nativeBranchLower, nativeBranchUpper] <;> omega
  apply Finset.Subset.antisymm
  · simpa only [bidirectionalNative_hull] using
      hull_contains mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1)
  · intro u hu
    exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by
      change u ∈ (bridge mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1)).finsetCells
      rw [hb]
      exact hu⟩

theorem bidirectionalNative_liveFat (mesh : ℕ) (p : Site 2) (backwards : Bool) :
    ∀ v ∈ live mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1), ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) v).upper j -
        (primitive mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) v).lower j := by
  apply live_fat
  · intro j
    change (mesh : ℤ) ∣ p j + (mesh : ℤ) - p j
    simpa only [add_sub_cancel_left] using dvd_refl (mesh : ℤ)
  · intro j
    apply Int.modEq_iff_dvd.mpr
    fin_cases j
    · cases backwards
      · change (mesh : ℤ) ∣ p 0 - (p 0 + 2 * (mesh : ℤ))
        convert dvd_mul_left (mesh : ℤ) (-2) using 1 <;> ring
      · change (mesh : ℤ) ∣ p 0 - (p 0 - 2 * (mesh : ℤ))
        convert dvd_mul_left (mesh : ℤ) 2 using 1 <;> ring
    · change (mesh : ℤ) ∣ p 1 - p 1
      exact ⟨0, by ring⟩
  · exact Int.ModEq.refl _

theorem TwoAxisCondition.exists_bidirectionalGroupedNativeOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K fat oldClear : ℕ, 0 < fat ∧ 0 < oldClear ∧
    ∀ (packetGap packetHeight : ℕ) (mesh : ℕ+),
    oldClear ≤ packetGap → a * M + packetGap ≤ packetHeight → fat ≤ mesh →
    2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
    ∀ (p : Site 2) (backwards : Bool) (start : ℤ) (height oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3),
    (mesh : ℕ) ≤ height → oldN ≤ oldCount →
    (∀ j, (old j).IsNestedIn (tailPrismBox start height (square mesh p))) →
    (∀ j k, (minimum : ℤ) ≤ (old j).upper k - (old j).lower k ∧
      (old j).upper k - (old j).lower k ≤ (oldBound : ℤ)) →
    (∀ j, (old j).lower 0 = start ∨ (oldClear : ℤ) ≤ (old j).lower 0 - start) →
    (∀ j, (old j).upper 0 = start + (height : ℤ) ∨ (oldClear : ℤ) ≤ start + (height : ℤ) - (old j).upper 0) →
    (∀ j k, (oldClear : ℤ) ≤ (old j).lower k.succ - p k ∧
      (oldClear : ℤ) ≤ p k + (mesh : ℤ) - (old j).upper k.succ) →
    Pairwise (fun j k => (old j).SeparatedBy (old k) (oldClear : ℤ)) →
    ∀ reflected : Bool,
    ∃ X : ExteriorReceiver P M a K packetGap (bidirectionalNativeRoom mesh p backwards start height),
      X.source = tailPrismBox start height (square mesh (bidirectionalNativeTarget mesh p backwards)) ∧
      X.axis = 0 ∧ X.reflected = reflected ∧ X.height = packetHeight ∧
      (∀ j : Fin 2, bidirectionalNativeTarget mesh p backwards j ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ bidirectionalNativeTarget mesh p backwards j + (mesh : ℤ)) ∧
      FiniteRegionTiling P (((bidirectionalNativeRoom mesh p backwards start height).finsetCells \
        Finset.univ.biUnion (fun j => (old j).finsetCells)) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P
        ((bidirectionalNativeRoom mesh p backwards start height).finsetCells \ Finset.univ.biUnion (fun j => (old j).finsetCells)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_oneSidedNativeOutlets_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, init⟩ := init M hM hDM
  refine ⟨minimum, hMin, fun a ha haM oldCount oldBound => ?_⟩
  obtain ⟨K, fat, oldClear, hFat, hOldClear, init⟩ := init a ha haM oldCount oldBound
  refine ⟨K, fat, oldClear, hFat, hOldClear, ?_⟩
  intro packetGap packetHeight mesh hGap hHeight hFatMesh hWidth p backwards start height oldN old hSourceHeight
    hCount hNest hOldWidth hLower hUpper hLateral hSep reflected
  have hBranch : (square (mesh : ℕ) p).upper 0 + (mesh : ℤ) ≤ bidirectionalNativeTarget mesh p backwards 0 ∨
      bidirectionalNativeTarget mesh p backwards 0 + (mesh : ℤ) + mesh ≤ (square (mesh : ℕ) p).lower 0 := by
    cases backwards <;> simp [square, bidirectionalNativeTarget] <;> omega
  have h := init packetGap packetHeight mesh hGap hHeight hFatMesh hWidth
    (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) start height hSourceHeight
    (fun j => by change (mesh : ℤ) ≤ p j + (mesh : ℤ) - p j; omega)
    hBranch (bidirectionalNative_liveFat mesh p backwards) oldN old hCount hNest hOldWidth hLower hUpper hLateral hSep reflected
  rw [bidirectionalNative_hull] at h
  simpa only [bidirectionalNative_cells, tailPrismCells_box, bidirectionalNativeRoom] using h

end ContinuousRectangleTilings
