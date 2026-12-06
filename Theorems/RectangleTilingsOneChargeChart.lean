import Theorems.RectangleTilingsLocallyBoundedRoutedChart
import Theorems.RectangleTilingsOneChargePathRouting

/-! Fill an arbitrarily large rectangular chart with two opposite
terminal charges. All geometric requirements are fixed by the local
hole catalogue and the charge on a single path. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_positiveOneChargeChart_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ oldCount oldBound : ℕ, ∀ charges : Finset (RectangleChargeRing P),
    ∃ K gap room : ℕ, 0 < room ∧
    ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
      (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)
      (G : SimpleGraph V) (start finish : V) (q : RectangleChargeRing P),
    G.Reachable start finish → q ∈ charges →
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (∀ v, (old v).card ≤ oldCount) →
    (∀ v p, p ∈ old v → (H v p).IsNestedIn (cell v)) →
    (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
      (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
    (∀ v p, p ∈ old v → ∀ j,
      ((H v p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H v p).lower j - (cell v).lower j) ∧
      ((H v p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H v p).upper j)) →
    (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (gap : ℤ)) →
    (∀ v, finiteRegionCharge P ((cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)) =
      (if v = finish then q else 0) - (if v = start then q else 0)) →
    ∀ frame : ∀ u v, u < v → G.Adj u v → OrientedFatFaceFrame cell (a * M + gap) u v,
    (∀ u v hu ha j, j ≠ (frame u v hu ha).frame.axis →
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame u v hu ha).frame.box.upper j - (frame u v hu ha).frame.box.lower j) →
    (∀ u v hu ha, Disjoint (frame u v hu ha).frame.box.finsetCells
      ((old u).biUnion (fun p => (H u p).finsetCells) ∪
        (old v).biUnion (fun p => (H v p).finsetCells))) →
    FiniteRegionTiling P (Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) := by
  classical
  obtain ⟨D, hD, chooseRoom⟩ := hP.exists_positiveRoutedChart_of_localDegree_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, hMin, hMinA, haM, chooseRoom⟩ := chooseRoom M hM hDM
  refine ⟨minimum, a, hMin, hMinA, haM, fun oldCount oldBound charges => ?_⟩
  let Q := charges ∪ charges.image Neg.neg
  obtain ⟨K, gap, room, hRoom, fill⟩ := chooseRoom 2 oldCount oldBound Q
  refine ⟨K, gap, room, hRoom, ?_⟩
  intro V ι _ _ cell old H G start finish q hReach hq hDis hWide hCount hNest
    hThickness hBoundary hOldSep hBalance frame hSlot hClear
  obtain ⟨f, hSupport, hValues, hDegree, hDiv⟩ := route_one_charge_on_simple_path G start finish hReach q
  have hAlphabet (e : V × V) (he : f e.1 e.2 ≠ 0) : f e.1 e.2 ∈ Q := by
    rcases hValues e.1 e.2 he with h | h
    · exact h.symm ▸ Finset.mem_union_left _ hq
    · exact h.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hq)
  let F (e : V × V) (h : f e.1 e.2 ≠ 0) :=
    frame e.1 e.2 (hSupport e.1 e.2 h).1 (hSupport e.1 e.2 h).2
  exact fill cell old H f hDis hWide hCount hNest hThickness hBoundary hOldSep
    (fun u v h => (hSupport u v h).1) hAlphabet hDegree (fun v => (hDiv v).trans (hBalance v).symm)
    F (fun e h j hj => hSlot e.1 e.2 (hSupport e.1 e.2 h).1 (hSupport e.1 e.2 h).2 j hj)
    (fun e h => hClear e.1 e.2 (hSupport e.1 e.2 h).1 (hSupport e.1 e.2 h).2)

end ContinuousRectangleTilings
