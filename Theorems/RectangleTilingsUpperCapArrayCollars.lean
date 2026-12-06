import Theorems.RectangleTilingsBoundedCapCollar
import Theorems.RectangleTilingsCapCollarAssembly
import Theorems.RectangleTilingsStationaryArrayHold

/-! Treat each held upper-cap array atom as its own literal inner column.
The positive cap collar exports at a fixed transverse clearance, and its
period charge leaves the cap auxiliary ledger unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 8100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped BigOperators Classical

theorem TwoAxisCondition.exists_upperCapArrayCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (base : HalfOpenLatticeBox 3) (scale height W margin pairGap : ℕ) (start space : ℤ)
      (U : ArrayBoundary P movie scale),
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let outer (p : ArrayCarrier P) := ambientColumnCollar base (box p) W
    minimum ≤ scale → minimum ≤ W → minimum ≤ height → pad ≤ W → (M : ℕ) ∣ W → 0 ≤ space →
    space + 2 * radius + (M : ℤ) < (W : ℤ) →
    (∀ p ∈ U.carriers, ∀ j, base.lower j + ((W + max margin pad : ℕ) : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + ((W + max margin pad : ℕ) : ℤ) ≤ base.upper j) →
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (box p).SeparatedBy (box q) ((pairGap + 2 * W : ℕ) : ℤ)) →
    (∀ p ∈ U.carriers, (box p).IsNestedIn (outer p) ∧ (outer p).IsNestedIn base) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (outer p).SeparatedBy (outer q) (pairGap : ℤ)) ∧
    (∀ p ∈ U.carriers, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn base → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (outer p) 0 → Q.SeparatedBy (box p) space) ∧
    (∃ S : ∀ p : ↥U.carriers, CapCollarPrimitives P M movie start height radius space (outer p.val) (box p.val),
      ∀ p q, let j := (S p).normal q
        (pad : ℤ) ≤ ((S p).box q).upper j - ((S p).box q).lower j ∧
        base.lower j + (pad : ℤ) ≤ ((S p).box q).lower j ∧ ((S p).box q).upper j + (pad : ℤ) ≤ base.upper j) ∧
    (∀ V : Finset (Site 3), (∀ p ∈ U.carriers, (outer p).finsetCells ⊆ V) →
      finiteRegionCharge (periodPalette M) (V \ U.footprintSupport) =
        finiteRegionCharge (periodPalette M) (V \ U.carriers.biUnion (fun p => (outer p).finsetCells))) := by
  obtain ⟨minimum, hMin, build⟩ := hP.exists_boundedCapCollar_four M hM radius hRadius pad
  refine ⟨minimum, hMin, ?_⟩
  intro base scale height W margin pairGap start space U box outer hScale hW hHeight hPadW hPeriod hSpace hWide hInset hPair
  have hBox (p : ↥U.carriers) (j : Fin 3) : (minimum : ℤ) ≤ (box p.val).upper j - (box p.val).lower j := by
    change (minimum : ℤ) ≤ (arrayFootprint movie (U.atom p.val) scale).upper j -
      (arrayFootprint movie (U.atom p.val) scale).lower j
    rw [arrayFootprint_width]
    exact Int.ofNat_le.mpr (hScale.trans (Nat.le_mul_of_pos_right _ (deleteAxisBox movie (U.atom p.val).tile.val j).pos))
  have hCut (p : ↥U.carriers) (j : Fin 3) : (box p.val).lower j < (box p.val).upper j := by
    have hw := hBox p j
    have h0 := Int.natCast_pos.mpr hMin
    omega
  have chooseCol (p : ↥U.carriers) := by
    have hInset := hInset p.val p.property
    have hNest : (box p.val).IsNestedIn base := by
      intro j
      have h := hInset j
      have h0 := Int.natCast_nonneg (W + max margin pad)
      exact ⟨by omega, (hCut p j).le, by omega⟩
    have hSmaller (j : Fin 3) : (box p.val).upper j - (box p.val).lower j < base.upper j - base.lower j := by
      have h := hInset j
      have h0 : (W : ℤ) ≤ ((W + max margin pad : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.le_add_right _ _)
      have hPos := Int.natCast_pos.mpr (hMin.trans_le hW)
      omega
    exact build base (box p.val) movie start height W margin space hNest (hBox p) hSmaller
      (fun j => ⟨Or.inr (by have := (hInset j).1; omega), Or.inr (by have := (hInset j).2; omega)⟩)
      hPeriod hW hHeight hSpace hWide
  choose hIn hOut hOuterWidth hGrow hWall hOutside S hSM using chooseCol
  have hSep (p q : ArrayCarrier P) (hp : p ∈ U.carriers) (hq : q ∈ U.carriers) (hpq : p ≠ q) :
      (outer p).SeparatedBy (outer q) (pairGap : ℤ) := by
    obtain ⟨j, hj⟩ := hPair hp hq hpq
    have hp := hGrow ⟨p, hp⟩ j
    have hq := hGrow ⟨q, hq⟩ j
    change (box p).lower j - (outer p).lower j ≤ (W : ℤ) ∧ (outer p).upper j - (box p).upper j ≤ (W : ℤ) at hp
    change (box q).lower j - (outer q).lower j ≤ (W : ℤ) ∧ (outer q).upper j - (box q).upper j ≤ (W : ℤ) at hq
    refine ⟨j, ?_⟩
    rcases hj with hj | hj
    · push_cast at hj
      exact Or.inl (by omega)
    · push_cast at hj
      exact Or.inr (by omega)
  refine ⟨(fun p hp => ⟨hIn ⟨p, hp⟩, hOut ⟨p, hp⟩⟩), (fun p hp q hq hn => hSep p q hp hq hn),
    (fun p hp => hOutside ⟨p, hp⟩), ⟨S, ?_⟩, ?_⟩
  · intro p q j
    have h := hSM p q
    have hNormal := (S p).normal_bounds q
    have hGap (b : Bool) : (annularGridInterval (outer p.val) (box p.val) j (some b)).2 -
        (annularGridInterval (outer p.val) (box p.val) j (some b)).1 = (W : ℤ) := by
      have hm := hInset p.val p.property j
      have hp := Int.natCast_pos.mpr (hMin.trans_le hW)
      have hBudget : (W : ℤ) ≤ ((W + max margin pad : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.le_add_right _ _)
      have hl : (box p.val).lower j ≠ base.lower j := by omega
      have hu : (box p.val).upper j ≠ base.upper j := by omega
      cases b <;> simp [outer, ambientColumnCollar, annularGridInterval, hl, hu]
    change ((S p).box q).lower j = _ ∧ ((S p).box q).upper j = _ at hNormal
    refine ⟨?_, h⟩
    rw [hNormal.1, hNormal.2, hGap]
    exact Int.ofNat_le.mpr hPadW
  · intro V hV
    have hApart : (U.carriers : Set (ArrayCarrier P)).PairwiseDisjoint (fun p => (outer p).finsetCells) :=
      fun p hp q hq hn => (hSep p q hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
    obtain ⟨hDis, hShellPair, hCover⟩ := collar_cores_cover_puncture U.carriers V
      (fun p => (outer p).finsetCells) (fun p => (box p).finsetCells)
      (fun p hp => (hIn ⟨p, hp⟩).finsetCells_subset) hV hApart
    have hShell : finiteRegionCharge (periodPalette M)
        (U.carriers.biUnion (fun p => (outer p).finsetCells \ (box p).finsetCells)) = 0 := by
      unfold finiteRegionCharge
      rw [Finset.sum_biUnion hShellPair]
      exact Finset.sum_eq_zero fun p hp => (S ⟨p, hp⟩).charge
    change finiteRegionCharge (periodPalette M) (V \ U.carriers.biUnion (fun p => (box p).finsetCells)) = _
    rw [← hCover, finiteRegionCharge_union _ _ _ hDis, hShell, add_zero]

end ContinuousRectangleTilings
