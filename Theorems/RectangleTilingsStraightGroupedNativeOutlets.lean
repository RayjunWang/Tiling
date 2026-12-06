import Theorems.RectangleTilingsOneSidedNativeOutlets

/-! A three-square straight native branch has exactly its rectangular
hull. Each fixed packet group keeps its early fragment clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition
open scoped Classical

def straightNativeTarget (mesh : ℕ) (p : Site 2) : Site 2 := ![p 0 + 2 * (mesh : ℤ), p 1]

def straightNativeBase (mesh : ℕ) (p : Site 2) : HalfOpenLatticeBox 2 :=
  ⟨p, ![p 0 + 3 * (mesh : ℤ), p 1 + (mesh : ℤ)]⟩

def straightNativeRoom (mesh : ℕ) (p : Site 2) (start : ℤ) (height : ℕ) : HalfOpenLatticeBox 3 :=
  tailPrismBox start height (straightNativeBase mesh p)

theorem straightNative_hull (mesh : ℕ) (p : Site 2) :
    hull mesh (square mesh p) (straightNativeTarget mesh p) (p 1) = straightNativeBase mesh p := by
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;>
    simp [hull, square, straightNativeTarget, straightNativeBase] <;>
    omega

theorem straightNative_cells (mesh : ℕ) (p : Site 2) :
    cells mesh (square mesh p) (straightNativeTarget mesh p) (p 1) = (straightNativeBase mesh p).finsetCells := by
  have hb : bridge mesh (square mesh p) (straightNativeTarget mesh p) (p 1) = straightNativeBase mesh p := by
    have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;>
      simp [bridge, square, straightNativeTarget, straightNativeBase] <;> omega
  apply Finset.Subset.antisymm
  · simpa only [straightNative_hull] using hull_contains mesh (square mesh p) (straightNativeTarget mesh p) (p 1)
  · intro u hu
    exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by
      change u ∈ (bridge mesh (square mesh p) (straightNativeTarget mesh p) (p 1)).finsetCells
      rw [hb]
      exact hu⟩

theorem straightNative_liveFat (mesh : ℕ) (p : Site 2) :
    ∀ v ∈ live mesh (square mesh p) (straightNativeTarget mesh p) (p 1), ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (square mesh p) (straightNativeTarget mesh p) (p 1) v).upper j -
        (primitive mesh (square mesh p) (straightNativeTarget mesh p) (p 1) v).lower j := by
  apply live_fat
  · intro j
    change (mesh : ℤ) ∣ p j + (mesh : ℤ) - p j
    simpa only [add_sub_cancel_left] using dvd_refl (mesh : ℤ)
  · intro j
    apply Int.modEq_iff_dvd.mpr
    fin_cases j
    · change (mesh : ℤ) ∣ p 0 - (p 0 + 2 * (mesh : ℤ))
      convert dvd_mul_left (mesh : ℤ) (-2) using 1 <;> ring
    · change (mesh : ℤ) ∣ p 1 - p 1
      exact ⟨0, by ring⟩
  · exact Int.ModEq.refl _

theorem TwoAxisCondition.exists_straightGroupedNativeOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K fat oldClear : ℕ, 0 < fat ∧ 0 < oldClear ∧
    ∀ (packetGap packetHeight : ℕ) (mesh : ℕ+),
    oldClear ≤ packetGap → a * M + packetGap ≤ packetHeight → fat ≤ mesh →
    2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
    ∀ (p : Site 2) (start : ℤ) (height oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3),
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
    ∃ X : ExteriorReceiver P M a K packetGap (straightNativeRoom mesh p start height),
      X.source = tailPrismBox start height (square mesh (straightNativeTarget mesh p)) ∧
      X.axis = 0 ∧ X.reflected = reflected ∧ X.height = packetHeight ∧
      (∀ j : Fin 2, straightNativeTarget mesh p j ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ straightNativeTarget mesh p j + (mesh : ℤ)) ∧
      FiniteRegionTiling P (((straightNativeRoom mesh p start height).finsetCells \
        Finset.univ.biUnion (fun j => (old j).finsetCells)) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P
        ((straightNativeRoom mesh p start height).finsetCells \ Finset.univ.biUnion (fun j => (old j).finsetCells)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_oneSidedNativeOutlets_three
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMin, init⟩ := init M hM hDM
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM oldCount oldBound
  obtain ⟨K, fat, oldClear, hFat, hOldClear, init⟩ := init a ha haM oldCount oldBound
  refine ⟨K, fat, oldClear, hFat, hOldClear, ?_⟩
  intro packetGap packetHeight mesh hGap hHeight hFatMesh hWidth p start height oldN old hSourceHeight
    hCount hNest hOldWidth hLower hUpper hLateral hSep reflected
  have h := init packetGap packetHeight mesh hGap hHeight hFatMesh hWidth
    (square mesh p) (straightNativeTarget mesh p) (p 1) start height hSourceHeight
    (fun j => by change (mesh : ℤ) ≤ p j + (mesh : ℤ) - p j; omega)
    (Or.inl (by change p 0 + (mesh : ℤ) + (mesh : ℤ) ≤ p 0 + 2 * (mesh : ℤ); omega))
    (straightNative_liveFat mesh p) oldN old hCount hNest hOldWidth hLower hUpper hLateral hSep reflected
  rw [straightNative_hull] at h
  simpa only [straightNative_cells, tailPrismCells_box, straightNativeRoom] using h

end ContinuousRectangleTilings
