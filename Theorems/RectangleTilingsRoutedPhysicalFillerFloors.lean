import Theorems.RectangleTilingsRoutedPhysicalFiller

/-! Physical complex routing with a prescribed phase-one scale and gap floor. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- First fix the terminal width threshold, then permit any phase-one
scale above it and any prescribed lower bound on the packet clearance. -/
theorem TwoAxisCondition.exists_routedFatComplex_physicalHole_fill_three_withFloors_periodBound {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ (N oldCount oldBound : ℕ) (C : Finset (RectangleChargeRing P)) (gapFloor : ℕ),
      ∃ K gap room : ℕ, gapFloor ≤ gap ∧
      ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
        (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3),
      Fintype.card V ≤ N →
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
  obtain ⟨D, hD, hPhysical⟩ := hP.exists_boundedPhysicalHoleFiller_three_periodBound
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, hMinimumPeriod, hPhysical⟩ := hPhysical M hM hDM
  refine ⟨minimum, hMin, hMinimumPeriod, ?_⟩
  intro a hMinA haM N oldCount oldBound C gapFloor
  have ha : 0 < a := hMin.trans_le hMinA
  obtain ⟨K, hRoute⟩ := hP.exists_routedFatComplex_fill_with_margin M a M.pos ha haM hM N C
  obtain ⟨margin, separation, room₀, hPhysical⟩ :=
    hPhysical (oldCount + N * N * K) (max oldBound (2 * (a * M)))
  let gap := max (max margin separation) gapFloor
  let room := max room₀ (2 * (a * M + gap))
  refine ⟨K, gap, room, le_max_right _ _, ?_⟩
  intro V ι inst inst₀ cell old H hN hDisjoint hRoom hCount hNested hThickness hBoundary hOldSep
    adj root hSymm hConn hCharge hZero frame hSlot hClear
  let hole (v : V) := (old v).biUnion (fun p => (H v p).finsetCells)
  have hRoom₀ (v : V) (j : Fin 3) : (room₀ : ℤ) ≤ (cell v).upper j - (cell v).lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hRoom v j)
  have hWide (v : V) (j : Fin 3) :
      2 * ((a * M + gap : ℕ) : ℤ) ≤ (cell v).upper j - (cell v).lower j := by
    have hr := (Int.ofNat_le.mpr (le_max_right room₀ (2 * (a * M + gap)))) |>.trans (hRoom v j)
    exact_mod_cast hr
  apply hRoute hN cell hole hDisjoint adj root hSymm hConn hCharge hZero gap frame hWide hSlot hClear
  intro E inst F hE hOuter hAvoid v hz
  have hOrdered : (cell v).lower 0 ≤ (cell v).upper 0 := by
    have hw := hWide v 0
    have hn : (0 : ℤ) ≤ (a * M + gap : ℕ) := Int.natCast_nonneg _
    omega
  rw [F.residual_eq hDisjoint (old v) (H v) v] at hz ⊢
  have hPrism := BoundedHoleSchedule.prismCells_eq (cell v) hOrdered
  rw [← hPrism] at hz ⊢
  apply hPhysical (BoundedHoleSchedule.footprint (cell v)) (F.allIndices (old v) v) (F.allBox (H v) v)
    ((cell v).lower 0) (BoundedHoleSchedule.depth (cell v)) (fun j => hRoom₀ v j.succ)
  · have hd := BoundedHoleSchedule.depth_cast (cell v) hOrdered
    have hr := hRoom₀ v 0
    omega
  · exact (F.all_count_le (old v) v).trans (Nat.add_le_add (hCount v) (Nat.mul_le_mul_right K hE))
  · exact F.all_physical_geometry minimum oldBound margin separation hMin hMinA
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) (old v) (H v) v hOrdered (hNested v) (hThickness v)
      (hBoundary v) (hOldSep v) hOuter (fun e he => F.avoids_incident_holes hole hAvoid e v he)
  · exact hz

theorem TwoAxisCondition.exists_routedFatComplex_physicalHole_fill_three_withFloors {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ (N oldCount oldBound : ℕ) (C : Finset (RectangleChargeRing P)) (gapFloor : ℕ),
      ∃ K gap room : ℕ, gapFloor ≤ gap ∧
      ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
        (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3),
      Fintype.card V ≤ N →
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
        (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) :=
  (hP.exists_routedFatComplex_physicalHole_fill_three_withFloors_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings
