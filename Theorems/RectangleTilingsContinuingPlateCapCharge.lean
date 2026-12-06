import Theorems.RectangleTilingsAlignedProjectedContinuingFamily
import Theorems.RectangleTilingsPhaseCapWrapperCharge

/-! A continuing plate's intersection with either actual processor cap
is neutral in the movie-projected palette. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.phaseCap_inter_periodicPlate_zero_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A B : HalfOpenLatticeBox 3) (axis helper : Fin 3) (hAxes : helper ≠ axis)
    (start finish : ℤ) (hWindow : start ≤ finish)
    (hNest : B.IsNestedIn A) (hPeriod : (M : ℤ) ∣ B.upper helper - B.lower helper) :
    finiteRegionCharge P (phaseCapCells A axis start finish ∩ B.finsetCells) = 0 := by
  let lo := max (B.lower axis) (min start (B.upper axis))
  let hi := min (B.upper axis) (max finish (B.lower axis))
  let L := B.axisSlab axis (B.lower axis) lo
  let R := B.axisSlab axis hi (B.upper axis)
  have hL : Disjoint L.finsetCells R.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (B.mem_axisSlab_finsetCells axis _ _ u).mp hu
    have k := (B.mem_axisSlab_finsetCells axis _ _ u).mp hv
    have hOrd := (hNest axis).2.1
    dsimp only [lo, hi] at h k
    omega
  have hRead : phaseCapCells A axis start finish ∩ B.finsetCells = L.finsetCells ∪ R.finsetCells := by
    ext u
    rw [Finset.mem_inter, Finset.mem_union]
    simp only [phaseCapCells, Finset.mem_union, L, R, HalfOpenLatticeBox.mem_axisSlab_finsetCells]
    constructor
    · rintro ⟨hCap, hB⟩
      have hb := (B.mem_finsetCells_iff u).mp hB
      rcases hCap with h | h
      · refine Or.inl ⟨(hb axis).1, ?_, fun j _ => hb j⟩
        have hs := h.2.1
        have hu := (hb axis).2
        dsimp only [lo]
        omega
      · refine Or.inr ⟨?_, (hb axis).2, fun j _ => hb j⟩
        have hs := h.1
        have hu := (hb axis).1
        dsimp only [hi]
        omega
    · rintro (h | h)
      · have hs : u axis < start := by dsimp only [lo] at h; omega
        have hbu : u axis < B.upper axis := by dsimp only [lo] at h; omega
        have hB : u ∈ B.finsetCells := (B.mem_finsetCells_iff u).mpr (fun j => by
          by_cases hj : j = axis
          · subst j
            exact ⟨h.1, hbu⟩
          · exact h.2.2 j hj)
        have hA := (A.mem_finsetCells_iff u).mp (hNest.finsetCells_subset hB)
        exact ⟨Or.inl ⟨(hA axis).1, hs, fun j _ => hA j⟩, hB⟩
      · have hs : finish ≤ u axis := by dsimp only [hi] at h; omega
        have hbl : B.lower axis ≤ u axis := by dsimp only [hi] at h; omega
        have hB : u ∈ B.finsetCells := (B.mem_finsetCells_iff u).mpr (fun j => by
          by_cases hj : j = axis
          · subst j
            exact ⟨hbl, h.2.1⟩
          · exact h.2.2 j hj)
        have hA := (A.mem_finsetCells_iff u).mp (hNest.finsetCells_subset hB)
        exact ⟨Or.inr ⟨hs, (hA axis).2, fun j _ => hA j⟩, hB⟩
  have hOrdL (j : Fin 3) : L.lower j ≤ L.upper j := by
    by_cases hj : j = axis
    · subst j
      simp only [L, HalfOpenLatticeBox.axisSlab, Function.update_self]
      exact le_max_left _ _
    · simpa only [L, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using (hNest j).2.1
  have hOrdR (j : Fin 3) : R.lower j ≤ R.upper j := by
    by_cases hj : j = axis
    · subst j
      simp only [R, HalfOpenLatticeBox.axisSlab, Function.update_self]
      exact min_le_left _ _
    · simpa only [R, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using (hNest j).2.1
  have hPL : (M : ℤ) ∣ L.upper helper - L.lower helper := by
    simpa only [L, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hAxes] using hPeriod
  have hPR : (M : ℤ) ∣ R.upper helper - R.lower helper := by
    simpa only [R, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hAxes] using hPeriod
  rw [hRead, finiteRegionCharge_union _ _ _ hL, hP.finiteRegionCharge_periodicSide_three M hM L hOrdL helper hPL,
    hP.finiteRegionCharge_periodicSide_three M hM R hOrdR helper hPR, zero_add]

theorem TwoAxisCondition.phaseWrapper_inter_periodicPlateFamily_zero_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    {ι : Type} (A : HalfOpenLatticeBox 3) (E : ι → HalfOpenLatticeBox 3) (I : Finset ι)
    (axis : Fin 3) (start finish : ℤ) (hWindow : start ≤ finish) (middle : Finset (Site 3))
    (hNest : ∀ p ∈ I, (E p).IsNestedIn A)
    (hPeriods : ∀ p ∈ I, ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j)
    (hDis : (I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells)
    (hGap : Disjoint middle (I.biUnion fun p => (E p).finsetCells)) :
    finiteRegionCharge P ((phaseCapCells A axis start finish ∪ middle) ∩ (I.biUnion fun p => (E p).finsetCells)) = 0 := by
  classical
  let cap := phaseCapCells A axis start finish
  have hExact : (cap ∪ middle) ∩ (I.biUnion fun p => (E p).finsetCells) =
      I.biUnion (fun p => cap ∩ (E p).finsetCells) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨h | h, ⟨p, hp, hv⟩⟩
      · exact ⟨p, hp, h, hv⟩
      · exact (Finset.disjoint_left.mp hGap h (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩)).elim
    · rintro ⟨p, hp, h, hv⟩
      exact ⟨Or.inl h, p, hp, hv⟩
  rw [hExact]
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion (by
    intro p hp q hq hn
    exact (hDis hp hq hn).mono Finset.inter_subset_right Finset.inter_subset_right)]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨j, hj, hDiv⟩ := hPeriods p hp
  exact hP.phaseCap_inter_periodicPlate_zero_three M hM A (E p) axis j hj start finish hWindow (hNest p hp) hDiv

end ContinuousRectangleTilings