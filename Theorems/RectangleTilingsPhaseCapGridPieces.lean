import Theorems.RectangleTilingsCapExteriorGrid
import Theorems.RectangleTilingsPositiveRoundedUnaryCaps
import Theorems.RectangleTilingsWallTrimmedAlignedCore
import Theorems.RectangleTilingsTailStrips

/-! The literal phase grid reduces the positive cap problem to at most four
corner prisms. The physical and continuing enclosures are reserved exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

private def CapGridCorner (B C : HalfOpenLatticeBox 2) : Prop :=
  ∀ j, C.lower j = B.lower j ∨ C.upper j = B.upper j

private theorem capGridCorners_card_le (B : HalfOpenLatticeBox 2)
    (J : Finset (HalfOpenLatticeBox 2))
    (hCorner : ∀ C ∈ J, CapGridCorner B C)
    (hPos : ∀ C ∈ J, ∀ j, C.lower j < C.upper j)
    (hPair : (J : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint HalfOpenLatticeBox.finsetCells) :
    J.card ≤ 4 := by
  let tag (C : HalfOpenLatticeBox 2) (j : Fin 2) := decide (C.upper j = B.upper j)
  have hTag : Set.InjOn tag (J : Set (HalfOpenLatticeBox 2)) := by
    intro C hC D hD he
    let x : Site 2 := fun j => if tag C j then B.upper j - 1 else B.lower j
    have mem (Q : HalfOpenLatticeBox 2) (hQ : Q ∈ J) (hQTag : tag Q = tag C) :
        x ∈ Q.finsetCells := by
      apply (Q.mem_finsetCells_iff x).mpr
      intro j
      have hp := hPos Q hQ j
      have hc := hCorner Q hQ j
      change Q.lower j ≤ (if tag C j then B.upper j - 1 else B.lower j) ∧
        (if tag C j then B.upper j - 1 else B.lower j) < Q.upper j
      rw [← hQTag]
      by_cases hu : Q.upper j = B.upper j
      · simp only [tag, decide_eq_true hu, if_true]
        omega
      · have hl := hc.resolve_right hu
        simp only [tag, decide_eq_false hu, Bool.false_eq_true, if_false]
        omega
    by_contra hn
    exact Finset.disjoint_left.mp (hPair hC hD hn) (mem C hC rfl) (mem D hD he.symm)
  have hCard : J.card ≤ (Finset.univ : Finset (Fin 2 → Bool)).card :=
    Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _) hTag
  simpa using hCard

theorem TwoAxisCondition.exists_phaseCapGridPieces_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∃ minimum : ℕ, ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (I : Finset ι)
      (reserve : ι → HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ),
    let levels := fun j => wallTrimmedGridCuts (B.lower j) (B.upper j) (phase j) mesh
    0 < mesh → minimum ≤ mesh → M ∣ mesh →
    (∀ j, ((4 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ i ∈ I, ∀ j, (reserve i).lower j ∈ levels j ∧ (reserve i).upper j ∈ levels j) →
    ∀ start : ℤ, ∀ height : ℕ, minimum ≤ height →
    ∃ ordinary corners : Finset (HalfOpenLatticeBox 2), corners.card ≤ 4 ∧
      (∀ C ∈ corners, C.IsGridCell levels ∧
        ∀ j, (C.lower j = B.lower j ∨ C.upper j = B.upper j) ∧
          (mesh : ℤ) ≤ C.upper j - C.lower j ∧ C.upper j - C.lower j < ((2 * mesh : ℕ) : ℤ)) ∧
      let prism := fun C => (tailPrismBox start height C).finsetCells
      (↑(ordinary ∪ corners) : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint prism ∧
      Disjoint ordinary corners ∧
      ((ordinary ∪ corners).biUnion prism) = prism B \ I.biUnion (fun i => prism (reserve i)) ∧
      FiniteRegionTiling P (ordinary.biUnion prism) := by
  obtain ⟨minimum, fill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨minimum, ?_⟩
  intro ι B I reserve phase mesh levels hMesh hMin hPeriod hSpan hReserve start height hHeight
  let N := Finset.univ.sup (fun j : Fin 2 => (levels j).card)
  have hN (j : Fin 2) : (levels j).card ≤ N :=
    Finset.le_sup (f := fun k => (levels k).card) (Finset.mem_univ j)
  have hB (j : Fin 2) : B.lower j ∈ levels j ∧ B.upper j ∈ levels j :=
    wallTrimmedGridCuts_walls _ _ _ _
  have hGap (j : Fin 2) : ∀ x y, x ∈ levels j → y ∈ levels j → x < y → (mesh : ℤ) ≤ y - x :=
    wallTrimmedGridCuts_gap _ _ _ _ ((Int.ofNat_le.mpr (by omega : mesh ≤ 4 * mesh)).trans (hSpan j))
  obtain ⟨G, _, hCover, hPair, hCells⟩ := exists_boxExteriorGridCover B I reserve levels N mesh hN hB hReserve hGap
  let ordinary := G.filter (fun C => ¬ CapGridCorner B C)
  let corners := G.filter (CapGridCorner B)
  let prism := fun C : HalfOpenLatticeBox 2 => (tailPrismBox start height C).finsetCells
  have hUnion : ordinary ∪ corners = G := by
    ext C
    by_cases hC : CapGridCorner B C <;> simp [ordinary, corners, hC]
  have hDistinct : Disjoint ordinary corners := Finset.disjoint_left.mpr (fun C ho hc =>
    (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hc).2)
  have hCornerSub : corners ⊆ G := Finset.filter_subset _ _
  have hOrdSub : ordinary ⊆ G := Finset.filter_subset _ _
  have hPairPrism : (G : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint prism := by
    intro C hc D hd hn
    apply Finset.disjoint_left.mpr
    intro u hu hv
    change u ∈ (tailPrismBox start height C).finsetCells at hu
    change u ∈ (tailPrismBox start height D).finsetCells at hv
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu hv
    exact Finset.disjoint_left.mp (hPair hc hd hn) hu.2.2 hv.2.2
  have hNest (C : HalfOpenLatticeBox 2) (hc : C ∈ G) : C.IsNestedIn B := by
    apply HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset (fun j => ((hCells C hc).1 j).2.2.1)
    intro u hu
    have hg := Finset.mem_biUnion.mpr ⟨C, hc, hu⟩
    rw [hCover] at hg
    exact (Finset.mem_sdiff.mp hg).1
  obtain ⟨B₀, _, _, hInset, hPhase, hNear⟩ := exists_wallTrimmedAlignedCore B phase mesh 0 hMesh (by simpa using hSpan)
  have hInner (j : Fin 2) : B₀.lower j ∈ levels j ∧ B₀.upper j ∈ levels j := by
    unfold levels wallTrimmedGridCuts
    have hL := (hInset j).1
    have hU := (hInset j).2
    have hNearL := (hNear j).1
    have hNearU := (hNear j).2
    have hw := hSpan j
    push_cast at hNearL hNearU hw
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (hPhase j).1⟩)),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (hPhase j).2⟩))⟩
  have hShort (C : HalfOpenLatticeBox 2) (hc : C ∈ corners) (j : Fin 2) :
      C.upper j - C.lower j < ((2 * mesh : ℕ) : ℤ) := by
    have hGrid := (hCells C (hCornerSub hc)).1
    have hInsetJ := hInset j
    have hNearJ := hNear j
    rcases (Finset.mem_filter.mp hc).2 j with hl | hu
    · rcases hGrid.level_outside (hInner j).1 with hh | hh
      · have hPos : (0 : ℤ) < mesh := by exact_mod_cast hMesh
        omega
      · omega
    · rcases hGrid.level_outside (hInner j).2 with hh | hh
      · omega
      · have hPos : (0 : ℤ) < mesh := by exact_mod_cast hMesh
        omega
  have hExact : G.biUnion prism = prism B \ I.biUnion (fun i => prism (reserve i)) := by
    have hMem (C : HalfOpenLatticeBox 2) (u : Site 3) : u ∈ prism C ↔
        start ≤ u 0 ∧ u 0 < start + (height : ℤ) ∧ (fun j => u j.succ) ∈ C.finsetCells := by
      unfold prism
      rw [← tailPrismCells_box, mem_tailPrismCells]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, hMem]
    have h := Finset.ext_iff.mp hCover (fun j : Fin 2 => u j.succ)
    simp only [Finset.mem_biUnion, Finset.mem_sdiff] at h
    constructor
    · rintro ⟨C, hc, hL, hU, hu⟩
      obtain ⟨hb, hv⟩ := h.mp ⟨C, hc, hu⟩
      exact ⟨⟨hL, hU, hb⟩, fun ⟨i, hi, _, _, hui⟩ => hv ⟨i, hi, hui⟩⟩
    · rintro ⟨⟨hL, hU, hb⟩, hv⟩
      obtain ⟨C, hc, hu⟩ := h.mpr ⟨hb, fun ⟨i, hi, hui⟩ => hv ⟨i, hi, hL, hU, hui⟩⟩
      exact ⟨C, hc, hL, hU, hu⟩
  refine ⟨ordinary, corners, capGridCorners_card_le B corners (fun C hc => (Finset.mem_filter.mp hc).2)
    (fun C hc j => ((hCells C (hCornerSub hc)).1 j).2.2.1)
    (fun _ hc _ hd hn => hPair (hCornerSub hc) (hCornerSub hd) hn), ?_,
    hUnion.symm ▸ hPairPrism, hDistinct, hUnion.symm ▸ hExact, ?_⟩
  · exact fun C hc => ⟨(hCells C (hCornerSub hc)).1, fun j => ⟨(Finset.mem_filter.mp hc).2 j,
      (hCells C (hCornerSub hc)).2 j, hShort C hc j⟩⟩
  apply FiniteRegionTiling.biUnion ordinary prism
    (fun _ hc _ hd hn => hPairPrism (hOrdSub hc) (hOrdSub hd) hn)
  intro C hc
  have hn := hNest C (hOrdSub hc)
  obtain ⟨j, hj⟩ : ∃ j, C.lower j ≠ B.lower j ∧ C.upper j ≠ B.upper j := by
    have h := (Finset.mem_filter.mp hc).2
    unfold CapGridCorner at h
    push Not at h
    exact h
  have hGrid := (hCells C (hOrdSub hc)).1
  have hLo := (hGrid j).2.2.1
  have hPL := wallTrimmedGridCut_phase_of_inside _ _ _ _ _ (hGrid j).1
    ((hn j).1.lt_of_ne (Ne.symm hj.1)) (hLo.trans_le (hn j).2.2)
  have hPU := wallTrimmedGridCut_phase_of_inside _ _ _ _ _ (hGrid j).2.1
    ((hn j).1.trans_lt hLo) ((hn j).2.2.lt_of_ne hj.2)
  have hDiv : (M : ℤ) ∣ C.upper j - C.lower j :=
    (Int.natCast_dvd_natCast.mpr hPeriod).trans (Int.modEq_iff_dvd.mp (hPL.trans hPU.symm))
  apply fill _ ?_ ⟨j.succ, hDiv⟩
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · change (minimum : ℤ) ≤ (start + (height : ℤ)) - start
    simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr hHeight)
  · exact (Int.ofNat_le.mpr hMin).trans ((hCells C (hOrdSub hc)).2 i)

end ContinuousRectangleTilings
