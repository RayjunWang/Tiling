import Theorems.RectangleTilingsRoutedFragmentHoles
import Theorems.RectangleTilingsBoundedMacroHoleFiller

/-! Positive filling of the literal routed rectangular punctures. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings
namespace RoutedFragmentHoles.Family

open BoundedHoleSchedule

variable {V E : Type} {P : Finset (Box 3)} {cell : V → HalfOpenLatticeBox 3} {M a K gap : ℕ}
    (F : RoutedFragmentHoles.Family (E := E) P cell M a K gap)

theorem all_bounds {ι : Type} [Fintype E] (old : Finset ι) (H : ι → HalfOpenLatticeBox 3)
    (v : V) (bound : ℕ)
    (hOld : ∀ p ∈ old, ∀ j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
      (H p).upper j - (H p).lower j ≤ (bound : ℤ)) :
    ∀ p ∈ F.allIndices old v, ∀ j,
      (a : ℤ) ≤ (F.allBox H v p).upper j - (F.allBox H v p).lower j ∧
      (F.allBox H v p).upper j - (F.allBox H v p).lower j ≤ ((max bound (2 * (a * M)) : ℕ) : ℤ) := by
  intro p hp j
  cases p with
  | inl p =>
    obtain ⟨hl, hu⟩ := hOld p (by simpa only [allIndices, Finset.inl_mem_disjSum] using hp) j
    exact ⟨hl, hu.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
  | inr p =>
    obtain ⟨hl, hu, _⟩ := F.thickness v p j
    refine ⟨hl, hu.trans ?_⟩
    exact_mod_cast le_max_right bound (2 * (a * M))

theorem all_geometry {ι : Type} [Fintype E] (ha : 0 < a) (old : Finset ι)
    (H : ι → HalfOpenLatticeBox 3) (v : V) (bound margin separation : ℕ)
    (hOrdered : (cell v).lower 0 ≤ (cell v).upper 0)
    (hMargin : margin ≤ gap) (hSeparation : separation ≤ gap)
    (hNested : ∀ p ∈ old, (H p).IsNestedIn (cell v))
    (hThickness : ∀ p ∈ old, ∀ j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
      (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hBoundary : ∀ p ∈ old, ∀ j,
      ((H p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell v).lower j) ∧
      ((H p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H p).upper j))
    (hOldSep : (old : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (gap : ℤ))
    (hOuter : Pairwise fun e f => Disjoint (F.outer e).frame.box.cells (F.outer f).frame.box.cells)
    (hAvoid : ∀ e, (v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) →
      Disjoint (F.outer e).frame.box.finsetCells (old.biUnion (fun p => (H p).finsetCells))) :
    Geometry a (max bound (2 * (a * M))) margin (separation : ℤ)
      ((cell v).lower 0) (depth (cell v)) (footprint (cell v)) (F.allIndices old v) (F.allBox H v) := by
  have hT := F.all_bounds old H v bound hThickness
  have hB := F.all_boundary_clearance ha old H v hBoundary
  have hS := F.all_separated ha old H v (fun p hp j => by have := (hThickness p hp j).1; omega)
    hOldSep hOuter hAvoid
  apply geometry_of_ambient (cell v) hOrdered a (max bound (2 * (a * M))) margin separation
    (F.allIndices old v) (F.allBox H v) (F.all_nested ha old H v hNested)
    (fun p hp j => (hT p hp j).1) (fun p hp j => (hT p hp j).2)
  · intro p hp j
    exact (hB p hp j).1.imp id (fun hg => by omega)
  · intro p hp j
    exact (hB p hp j).2.imp id (fun hg => by omega)
  · intro p hp q hq hpq
    obtain ⟨j, hj⟩ := hS hp hq hpq
    exact ⟨j, hj.imp (fun hg => by omega) (fun hg => by omega)⟩

theorem all_macro_sides {ι : Type} [Fintype E] (ha : 0 < a) (old : Finset ι)
    (H : ι → HalfOpenLatticeBox 3) (v : V) (macroBound : ℕ) (hMacroBound : 2 * M ≤ macroBound)
    (hOld : ∀ p ∈ old, ∀ j, ∃ n : ℕ+, (n : ℕ) ≤ macroBound ∧
      (footprint (H p)).upper j - (footprint (H p)).lower j = ((a * (n : ℕ) : ℕ) : ℤ)) :
    ∀ p ∈ F.allIndices old v, ∀ j, ∃ n : ℕ+, (n : ℕ) ≤ macroBound ∧
      (footprint (F.allBox H v p)).upper j - (footprint (F.allBox H v p)).lower j =
        ((a * (n : ℕ) : ℕ) : ℤ) := by
  intro p hp j
  cases p with
  | inl p =>
    exact hOld p (by simpa only [allIndices, Finset.inl_mem_disjSum] using hp) j
  | inr p =>
    obtain ⟨n, hn, hb, he⟩ := F.width_multiples ha v p j.succ
    exact ⟨⟨n, hn⟩, hb.trans hMacroBound, he⟩

end RoutedFragmentHoles.Family

/-- The checked bounded-hole theorem fills actual routed fragments.
The separation budget is shared by the retained outer-window collars,
old-hole clearances, and the positive local filler. -/
theorem TwoAxisCondition.exists_routedFragmentCellFiller_three_uniform_scale {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ A : ℕ, 0 < A ∧ ∀ a : ℕ, A ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ (macroBound countBound : ℕ), 0 < macroBound → (M : ℕ) ∣ macroBound →
      2 * (M : ℕ) ≤ macroBound →
      ∀ oldBound : ℕ, ∃ gap width heightMin : ℕ,
      ∀ {V E ι : Type} [Fintype E] (cell : V → HalfOpenLatticeBox 3) (packetBound : ℕ)
        (F : RoutedFragmentHoles.Family (E := E) P cell M a packetBound gap)
        (old : Finset ι) (H : ι → HalfOpenLatticeBox 3) (v : V),
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
      (cell v).lower 0 ≤ (cell v).upper 0 →
      (∀ j : Fin 2, (width : ℤ) ≤ (cell v).upper j.succ - (cell v).lower j.succ) →
      heightMin ≤ BoundedHoleSchedule.depth (cell v) →
      old.card + Fintype.card E * packetBound ≤ countBound →
      (∀ p ∈ old, (H p).IsNestedIn (cell v)) →
      (∀ p ∈ old, ∀ j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ old, ∀ j,
        ((H p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell v).lower j) ∧
        ((H p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H p).upper j)) →
      ((old : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (gap : ℤ)) →
      (Pairwise fun e f => Disjoint (F.outer e).frame.box.cells (F.outer f).frame.box.cells) →
      (∀ e, (v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) →
        Disjoint (F.outer e).frame.box.finsetCells (old.biUnion (fun p => (H p).finsetCells))) →
      (∀ p ∈ old, ∀ j, ∃ n : ℕ+, (n : ℕ) ≤ macroBound ∧
        (BoundedHoleSchedule.footprint (H p)).upper j - (BoundedHoleSchedule.footprint (H p)).lower j =
          ((a * (n : ℕ) : ℕ) : ℤ)) →
      finiteRegionCharge P (((cell v).finsetCells \ old.biUnion (fun p => (H p).finsetCells)) \
        Finset.univ.biUnion (fun e : E => (F.packet e).region)) = 0 →
      FiniteRegionTiling P (((cell v).finsetCells \ old.biUnion (fun p => (H p).finsetCells)) \
        Finset.univ.biUnion (fun e : E => (F.packet e).region)) := by
  classical
  obtain ⟨D, hD, hFill⟩ := hP.exists_boundedMacroHoleFiller_three_uniform_scale
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨A, hA, hFill⟩ := hFill M hM hDM
  refine ⟨A, hA, fun a haA haM macroBound countBound hK hKd hKM oldBound => ?_⟩
  obtain ⟨margin, separation, width, heightMin, hFill⟩ :=
    hFill a haA haM macroBound countBound hK hKd (max oldBound (2 * (a * M)))
  let gap := max margin separation
  refine ⟨gap, width, heightMin, ?_⟩
  intro V E ι inst cell packetBound F old H v hcell hOrdered hWidth hHeight hCount hNested hThickness
    hBoundary hOldSep hOuter hAvoid hMacro hZero
  have ha : 0 < a := hA.trans_le haA
  rw [F.residual_eq hcell old H v] at hZero ⊢
  have hPrism := BoundedHoleSchedule.prismCells_eq (cell v) hOrdered
  rw [← hPrism] at hZero ⊢
  exact hFill (BoundedHoleSchedule.footprint (cell v)) (F.allIndices old v) (F.allBox H v)
    ((cell v).lower 0) (BoundedHoleSchedule.depth (cell v)) hWidth hHeight
    ((F.all_count_le old v).trans hCount)
    (F.all_geometry ha old H v oldBound margin separation hOrdered (le_max_left _ _) (le_max_right _ _)
      hNested hThickness hBoundary hOldSep hOuter hAvoid)
    (F.all_macro_sides ha old H v macroBound hKM hMacro) hZero

/-- A connected fat complex with bounded rectangular macro holes is
filled positively from its exact zero total charge. Routed face packets
are actual positive regions, and the remaining cell fillers are supplied
by the proved three-dimensional bounded-hole theorem. -/
theorem TwoAxisCondition.exists_routedFatComplex_macroHole_fill_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ A : ℕ, 0 < A ∧ ∀ a : ℕ, A ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ (macroBound N oldCount oldBound : ℕ) (C : Finset (RectangleChargeRing P)),
      0 < macroBound → (M : ℕ) ∣ macroBound → 2 * (M : ℕ) ≤ macroBound →
      ∃ K gap width heightMin : ℕ,
      ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
        (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3),
      Fintype.card V ≤ N →
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
      (∀ v j, 2 * ((a * M + gap : ℕ) : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
      (∀ v (j : Fin 2), (width : ℤ) ≤ (cell v).upper j.succ - (cell v).lower j.succ) →
      (∀ v, heightMin ≤ BoundedHoleSchedule.depth (cell v)) →
      (∀ v, (old v).card ≤ oldCount) →
      (∀ v p, p ∈ old v → (H v p).IsNestedIn (cell v)) →
      (∀ v p, p ∈ old v → ∀ j, (a : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
      (∀ v p, p ∈ old v → ∀ j,
        ((H v p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H v p).lower j - (cell v).lower j) ∧
        ((H v p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H v p).upper j)) →
      (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (gap : ℤ)) →
      (∀ v p, p ∈ old v → ∀ j, ∃ n : ℕ+, (n : ℕ) ≤ macroBound ∧
        (BoundedHoleSchedule.footprint (H v p)).upper j - (BoundedHoleSchedule.footprint (H v p)).lower j =
          ((a * (n : ℕ) : ℕ) : ℤ)) →
      ∀ (adj : V → V → Prop) (root : V), Symmetric adj →
      (∀ v, Relation.ReflTransGen adj root v) →
      (∀ v, finiteRegionCharge P ((cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)) ∈ C) →
      finiteRegionCharge P (Finset.univ.biUnion (fun v =>
        (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) = 0 →
      ∀ frame : ∀ u v, u < v → adj u v → OrientedFatFaceFrame cell (a * M + gap) u v,
      (∀ u v huv hAdj j, j ≠ (frame u v huv hAdj).frame.axis →
        2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
          (frame u v huv hAdj).frame.box.upper j - (frame u v huv hAdj).frame.box.lower j) →
      (∀ u v huv hAdj, Disjoint (frame u v huv hAdj).frame.box.finsetCells
        ((old u).biUnion (fun p => (H u p).finsetCells) ∪ (old v).biUnion (fun p => (H v p).finsetCells))) →
      FiniteRegionTiling P (Finset.univ.biUnion (fun v =>
        (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) := by
  classical
  obtain ⟨D, hD, hCell⟩ := hP.exists_routedFragmentCellFiller_three_uniform_scale
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨A, hA, hCell⟩ := hCell M hM hDM
  refine ⟨A, hA, fun a haA haM macroBound N oldCount oldBound C hMacroPos hMacroDiv hMacroSize => ?_⟩
  have ha : 0 < a := hA.trans_le haA
  obtain ⟨K, hRoute⟩ := hP.exists_routedFatComplex_fill_with_margin M a M.pos ha haM hM N C
  obtain ⟨gap, width, heightMin, hCell⟩ :=
    hCell a haA haM macroBound (oldCount + N * N * K) hMacroPos hMacroDiv hMacroSize oldBound
  refine ⟨K, gap, width, heightMin, ?_⟩
  intro V ι inst inst₀ cell old H hN hDisjoint hWide hWidth hHeight hCount hNested hThickness hBoundary
    hOldSep hMacro adj root hSymm hConn hCharge hZero frame hSlot hClear
  let hole (v : V) := (old v).biUnion (fun p => (H v p).finsetCells)
  apply hRoute hN cell hole hDisjoint adj root hSymm hConn hCharge hZero gap frame hWide hSlot hClear
  intro E inst F hE hOuter hAvoid v hz
  have hOrdered : (cell v).lower 0 ≤ (cell v).upper 0 := by
    have hw := hWide v 0
    have hnonneg : (0 : ℤ) ≤ (a * M + gap : ℕ) := Int.natCast_nonneg _
    omega
  exact hCell cell K F (old v) (H v) v hDisjoint hOrdered (hWidth v) (hHeight v)
    (Nat.add_le_add (hCount v) (Nat.mul_le_mul_right K hE))
    (hNested v) (hThickness v) (hBoundary v) (hOldSep v) hOuter
    (fun e he => F.avoids_incident_holes hole hAvoid e v he) (hMacro v) hz

end ContinuousRectangleTilings
