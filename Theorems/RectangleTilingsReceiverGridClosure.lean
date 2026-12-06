import Theorems.RectangleTilingsExteriorReceiverWindow
import Theorems.RectangleTilingsRetainedGridWindows
import Theorems.RectangleTilingsMarkedChartHoleFamilies

/-! Positive joint closure of literal native packets in discovered coarse grid cells. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Small native charts remain outside this bulk filler. Their exact
outgoing packets enter preselected coarse grid windows. The actual
chart indices, legal old-hole inventories, disjointness and positive
bulk filling are all derived from the window geometry. -/
theorem TwoAxisCondition.exists_positiveReceiverGridWindows_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap : ℕ, clearance ≤ gap →
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
        (levels : Fin 3 → Finset ℤ), (∀ v, (A.cell v).IsGridCell levels) → A.count ≤ N →
      ∀ {κ : Type} [Fintype κ] (R window : κ → HalfOpenLatticeBox 3)
        (X : ∀ i, ExteriorReceiver P M a K gap (R i)),
      Function.Injective window → (∀ i, (window i).IsGridCell levels) →
      (∀ i, (window i).lower ∈ region) →
      (∀ i, Disjoint region (R i).finsetCells) →
      (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, (window i).lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
        (X i).receivingBox.upper (X i).axis ≤ (window i).upper (X i).axis) →
      (∀ i j, j ≠ (X i).axis → (window i).lower j ≤ (X i).frame.frame.box.lower j ∧
        (X i).frame.frame.box.upper j ≤ (window i).upper j) →
      (∀ i j, j ≠ (X i).axis → (R i).lower j ≤ (window i).lower j ∧
        (window i).upper j ≤ (R i).upper j) →
      (∀ i, if (X i).reflected then (window i).upper (X i).axis = (R i).lower (X i).axis
        else (window i).lower (X i).axis = (R i).upper (X i).axis) →
      let outputs := Finset.univ.biUnion fun i => (X i).output
      outputs ⊆ region ∧ (Pairwise fun i k => Disjoint (X i).output (X k).output) ∧
        (finiteRegionCharge P (region \ outputs) = 0 → FiniteRegionTiling P (region \ outputs)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N hMinA => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill N K (2 * (a * M))
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap region A levels hGrid hN κ inst R window X hWindowInj hWindowGrid hWindowLower
    hOmit hR hNormal hTangent hCover hShared outputs
  obtain ⟨mark, hMarkInj, hCell⟩ := A.retains_injective_gridWindows levels hGrid
    window hWindowGrid hWindowLower hWindowInj
  have ha : 0 < a := hMin.trans_le hMinA
  choose H hLiteral hNest hWidth hHoleClear hSep using fun i =>
    (X i).exists_windowFragments ha A (Int.natCast_pos.mpr hFat) (mark i) (hOmit i) (hR i)
      (by rw [hCell i]; exact hNormal i)
      (by rw [hCell i]; exact hTangent i)
      (by rw [hCell i]; exact hCover i)
      (by rw [hCell i]; exact hShared i) hGap
  have hOutSub : outputs ⊆ region := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    rw [← hLiteral i] at hi
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hi
    exact A.cell_subset (mark i) ((hNest i p).finsetCells_subset hp)
  have hOutPair : Pairwise fun i k => Disjoint (X i).output (X k).output := by
    intro i k hik
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [← hLiteral i] at hx
    rw [← hLiteral k] at hy
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hy
    exact Set.disjoint_left.mp (A.disjoint (hMarkInj.ne hik))
      (((A.cell (mark i)).mem_finsetCells_iff x).mp ((hNest i p).finsetCells_subset hp))
      (((A.cell (mark k)).mem_finsetCells_iff x).mp ((hNest k q).finsetCells_subset hq))
  refine ⟨hOutSub, hOutPair, ?_⟩
  have hExact : (Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (H i p).finsetCells) = outputs :=
    Finset.biUnion_congr rfl (fun i _ => hLiteral i)
  have hFinish := fill A mark (fun i => (X i).packet.count) H hMarkInj hN
    (fun i => (X i).packet.count_le) hNest
    (fun i p j => ⟨(Int.ofNat_le.mpr hMinA).trans (hWidth i p j).1, by
      push_cast
      simpa only [Nat.cast_mul] using (hWidth i p j).2⟩) hHoleClear hSep
  rw [hExact] at hFinish
  exact hFinish

end ContinuousRectangleTilings
