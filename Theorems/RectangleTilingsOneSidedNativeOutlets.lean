import Theorems.RectangleTilingsOneSidedNativeChart
import Theorems.RectangleTilingsFinitePhysicalWindowOutlet
import Theorems.RectangleTilingsWholeFingerPositiveOutlets

/-! An actual grouped cap inventory enters a native branch at its literal
producer face. The branch never requires padding into that producer. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem TwoAxisCondition.exists_oneSidedNativeOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (packetGap packetHeight : ℕ) (mesh : ℕ+),
      clear ≤ packetGap → a * M + packetGap ≤ packetHeight → fat ≤ mesh →
      2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
      ∀ (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ),
      (mesh : ℕ) ≤ height → (∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j) →
      (T.upper 0 + (mesh : ℤ) ≤ q 0 ∨ q 0 + (mesh : ℤ) + mesh ≤ T.lower 0) →
      (∀ v ∈ live mesh T q y, ∀ j,
        (mesh : ℤ) ≤ (primitive mesh T q y v).upper j - (primitive mesh T q y v).lower j) →
      ∀ (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3), oldN ≤ oldCount →
      (∀ p, (old p).IsNestedIn (tailPrismBox start height T)) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p, (old p).lower 0 = start ∨ (clear : ℤ) ≤ (old p).lower 0 - start) →
      (∀ p, (old p).upper 0 = start + (height : ℤ) ∨ (clear : ℤ) ≤ start + (height : ℤ) - (old p).upper 0) →
      (∀ p j, (clear : ℤ) ≤ (old p).lower j.succ - T.lower j ∧
        (clear : ℤ) ≤ T.upper j - (old p).upper j.succ) →
      Pairwise (fun p r => (old p).SeparatedBy (old r) (clear : ℤ)) →
      ∀ reflected : Bool,
      ∃ X : ExteriorReceiver P M a K packetGap (tailPrismBox start height (hull mesh T q y)),
        X.source = tailPrismBox start height (square mesh q) ∧ X.axis = 0 ∧ X.reflected = reflected ∧
        X.height = packetHeight ∧
        (∀ j : Fin 2, q j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ q j + (mesh : ℤ)) ∧
        FiniteRegionTiling P ((tailPrismCells start height (cells mesh T q y) \
          Finset.univ.biUnion (fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          (tailPrismCells start height (cells mesh T q y) \ Finset.univ.biUnion (fun p => (old p).finsetCells)) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_positiveFinitePhysicalWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a ha haM oldCount oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, init⟩ := init a ha haM 7 oldCount oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro packetGap packetHeight mesh hPacketGap hPacketHeight hFatMesh hWidthMesh
    T q y start height hHeight hTFat hClearSource hLive oldN old hCount hNested hOldWidth
    hOldLower hOldUpper hLateral hOldSep reflected
  obtain ⟨A₀, src, dst, hA, hSrc, hDst, hNe⟩ := exists_nativePrismChart mesh T q y start height
    hHeight hTFat hClearSource hLive
  let U := tailPrismCells start height (cells mesh T q y)
  let E := tailPrismBox start height (hull mesh T q y)
  let source := tailPrismBox start height T
  let A := A₀.lowerFat fat (Int.ofNat_le.mpr hFatMesh)
  have hUE : U ⊆ E.finsetCells := by
    intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    rw [show E = tailPrismBox start height (hull mesh T q y) from rfl, ← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hull_contains mesh T q y hp⟩
  have hOldClear (p : Fin oldN) : A.HoleClear clear src (old p) := by
    apply A.holeClear_in_sourcePrism (Int.natCast_pos.mpr hFat) E source (old p) src hUE hSrc
      ⟨rfl, rfl⟩ clear (hOldLower p) (hOldUpper p)
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact hLateral p 0
    · exact hLateral p 1
  have hPos (j : Fin 3) : (A.cell dst).lower j < (A.cell dst).upper j := by
    have hw := A.width dst j
    have hf := Int.natCast_pos.mpr hFat
    omega
  have hTarget : (A.cell dst).IsNestedIn E := by
    have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset dst).trans hUE)
    exact fun j => ⟨(hb j).1, (hPos j).le, (hb j).2⟩
  have hFace : if reflected then (A.cell dst).lower 0 = E.lower 0 else (A.cell dst).upper 0 = E.upper 0 := by
    change if reflected then (A₀.cell dst).lower 0 = E.lower 0 else (A₀.cell dst).upper 0 = E.upper 0
    rw [hDst]
    cases reflected <;> rfl
  have hDepth : ((a * M + packetGap : ℕ) : ℤ) ≤ (A.cell dst).upper 0 - (A.cell dst).lower 0 := by
    have hm := Int.ofNat_le.mpr hWidthMesh
    have hh := Int.ofNat_le.mpr hHeight
    change _ ≤ (A₀.cell dst).upper 0 - (A₀.cell dst).lower 0
    rw [hDst]
    change _ ≤ start + (height : ℤ) - start
    push_cast at hm
    omega
  have hWidth (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + packetGap : ℕ) : ℤ) + 2 * (packetGap : ℤ) +
        ((K * (a * M + M + packetGap) : ℕ) : ℤ) ≤ (A.cell dst).upper j - (A.cell dst).lower j := by
    change _ ≤ (A₀.cell dst).upper j - (A₀.cell dst).lower j
    rw [hDst]
    have hm := Int.ofNat_le.mpr hWidthMesh
    push_cast at hm
    fin_cases j
    · exact (hj rfl).elim
    · change _ ≤ q 0 + (mesh : ℤ) - q 0
      omega
    · change _ ≤ q 1 + (mesh : ℤ) - q 1
      omega
  obtain ⟨X, hSource, hAxis, hReflected, hOutputHeight, hFrame, hPositive, hCharge⟩ :=
    init packetGap packetHeight hPacketGap hPacketHeight E A src dst oldN old (A.cell dst) 0 reflected
      hNe hCount hA hUE (fun p => by change (old p).IsNestedIn (A₀.cell src); rw [hSrc]; exact hNested p)
      hOldWidth hOldClear hOldSep hTarget (fun j => ⟨le_rfl, (hPos j).le, le_rfl⟩) hFace hDepth hWidth
  refine ⟨X, hSource.trans hDst, hAxis, hReflected, hOutputHeight, ?_, hPositive, hCharge⟩
  intro j
  have hh := hFrame j.succ (Fin.succ_ne_zero j)
  change (A₀.cell dst).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
    X.frame.frame.box.upper j.succ ≤ (A₀.cell dst).upper j.succ at hh
  rw [hDst] at hh
  exact hh

end ContinuousRectangleTilings
