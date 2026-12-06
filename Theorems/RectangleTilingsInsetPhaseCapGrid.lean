import Theorems.RectangleTilingsPhaseCapGridPieces

/-! Coalesce the near-wall intervals using existing fine phase cuts. Every
uncovered cap corner then has an entire fine-grid interval inside the
aligned inner base in each lateral coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def insetPhaseCapCuts (A B : HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ) (j : Fin 2) :
    Finset ℤ :=
  (wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh).filter fun q =>
    q = A.lower j ∨ q = A.upper j ∨ B.lower j + (mesh : ℤ) ≤ q ∧ q + (mesh : ℤ) ≤ B.upper j

theorem mem_insetPhaseCapCuts_of_wall_or_margin (A B : HalfOpenLatticeBox 2)
    (phase : Site 2) (mesh : ℕ) (j : Fin 2) (q : ℤ)
    (hNearL : B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ))
    (hNearU : A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ))
    (hGrid : q ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh)
    (hClear : q = A.lower j ∨ q = A.upper j ∨
      A.lower j + ((3 * mesh : ℕ) : ℤ) ≤ q ∧ q + ((3 * mesh : ℕ) : ℤ) ≤ A.upper j) :
    q ∈ insetPhaseCapCuts A B phase mesh j := by
  refine Finset.mem_filter.mpr ⟨hGrid, hClear.imp_right (Or.imp_right ?_)⟩
  intro h
  push_cast at h hNearL hNearU
  exact ⟨by omega, by omega⟩

theorem insetPhaseCapCuts_inner (A B : HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ) (j : Fin 2)
    (hInset : (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j)
    (hPhase : B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)])
    (hWidth : ((2 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j) :
    B.lower j + (mesh : ℤ) ∈ insetPhaseCapCuts A B phase mesh j ∧
      B.upper j - (mesh : ℤ) ∈ insetPhaseCapCuts A B phase mesh j := by
  have hStep : (mesh : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hl : B.lower j + (mesh : ℤ) ≡ phase j [ZMOD (mesh : ℤ)] := by
    simpa only [add_zero] using hPhase.1.add hStep
  have hu : B.upper j - (mesh : ℤ) ≡ phase j [ZMOD (mesh : ℤ)] := by
    simpa only [sub_zero] using hPhase.2.sub hStep
  have hM : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  push_cast at hWidth
  constructor
  · refine Finset.mem_filter.mpr ⟨?_, Or.inr (Or.inr ⟨le_rfl, by omega⟩)⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hl⟩))
  · refine Finset.mem_filter.mpr ⟨?_, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hu⟩))

private def HitsBothWalls (A C : HalfOpenLatticeBox 2) : Prop :=
  ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j

private theorem wallCorner_count_le (A : HalfOpenLatticeBox 2)
    (G : Finset (HalfOpenLatticeBox 2))
    (hCorner : ∀ C ∈ G, HitsBothWalls A C)
    (hPos : ∀ C ∈ G, ∀ j, C.lower j < C.upper j)
    (hPair : (G : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint HalfOpenLatticeBox.finsetCells) :
    G.card ≤ 4 := by
  let key (C : HalfOpenLatticeBox 2) (j : Fin 2) := decide (C.lower j = A.lower j)
  have inj : Set.InjOn key (G : Set (HalfOpenLatticeBox 2)) := by
    intro C hC D hD he
    let x : Site 2 := fun j => if key C j then A.lower j else A.upper j - 1
    have hit (Q : HalfOpenLatticeBox 2) (hq : Q ∈ G) (hKey : key Q = key C) : x ∈ Q.finsetCells := by
      apply (Q.mem_finsetCells_iff x).mpr
      intro j
      have h := hPos Q hq j
      have hw := hCorner Q hq j
      dsimp only [x]
      rw [← hKey]
      by_cases hl : Q.lower j = A.lower j
      · simp only [key, decide_eq_true hl, if_true]
        omega
      · have hu := hw.resolve_left hl
        simp only [key, decide_eq_false hl, Bool.false_eq_true, if_false]
        omega
    by_contra hn
    exact Finset.disjoint_left.mp (hPair hC hD hn) (hit C hC rfl) (hit D hD he.symm)
  have h := Finset.card_le_card_of_injOn key (t := Finset.univ) (fun _ _ => Finset.mem_univ _) inj
  simpa using h

theorem TwoAxisCondition.exists_insetPhaseCapGridPieces_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∃ minimum : ℕ, ∀ {ι : Type} (A B : HalfOpenLatticeBox 2) (I : Finset ι)
      (reserve : ι → HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ),
    let levels := insetPhaseCapCuts A B phase mesh
    0 < mesh → minimum ≤ mesh → M ∣ mesh →
    (∀ j, (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j) →
    (∀ j, B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ i ∈ I, ∀ j, (reserve i).lower j ∈ levels j ∧ (reserve i).upper j ∈ levels j) →
    ∀ start : ℤ, ∀ height : ℕ, minimum ≤ height →
    ∃ ordinary corners : Finset (HalfOpenLatticeBox 2), corners.card ≤ 4 ∧
      (∀ C ∈ corners, C.IsGridCell levels ∧
        (∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
          (mesh : ℤ) ≤ C.upper j - C.lower j ∧ C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ)) ∧
        ∃ F : HalfOpenLatticeBox 2, F.IsNestedIn C ∧ F.IsNestedIn B ∧
          ∀ j, F.upper j - F.lower j = (mesh : ℤ)) ∧
      let prism := fun C => (tailPrismBox start height C).finsetCells
      (↑(ordinary ∪ corners) : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint prism ∧
      Disjoint ordinary corners ∧
      ((ordinary ∪ corners).biUnion prism) = prism A \ I.biUnion (fun i => prism (reserve i)) ∧
      FiniteRegionTiling P (ordinary.biUnion prism) := by
  obtain ⟨minimum, fill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨minimum, ?_⟩
  intro ι A B I reserve phase mesh levels hMesh hMin hPeriod hInset hNear hPhase hWidth hReserve start height hHeight
  let N := Finset.univ.sup (fun j : Fin 2 => (levels j).card)
  have hN (j : Fin 2) : (levels j).card ≤ N :=
    Finset.le_sup (f := fun k => (levels k).card) (Finset.mem_univ j)
  have hWalls (j : Fin 2) : A.lower j ∈ levels j ∧ A.upper j ∈ levels j :=
    ⟨Finset.mem_filter.mpr ⟨(wallTrimmedGridCuts_walls _ _ _ _).1, Or.inl rfl⟩,
      Finset.mem_filter.mpr ⟨(wallTrimmedGridCuts_walls _ _ _ _).2, Or.inr (Or.inl rfl)⟩⟩
  have hGap (j : Fin 2) : ∀ x y, x ∈ levels j → y ∈ levels j → x < y → (mesh : ℤ) ≤ y - x := by
    intro x y hx hy hxy
    apply wallTrimmedGridCuts_gap (A.lower j) (A.upper j) (phase j) mesh _
      x y (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    have h := hInset j
    have hw := hWidth j
    push_cast at hw
    omega
  obtain ⟨G, _, hCover, hPair, hCells⟩ := exists_boxExteriorGridCover A I reserve levels N mesh hN hWalls hReserve hGap
  let ordinary := G.filter (fun C => ¬ HitsBothWalls A C)
  let corners := G.filter (HitsBothWalls A)
  let prism := fun C : HalfOpenLatticeBox 2 => (tailPrismBox start height C).finsetCells
  have hUnion : ordinary ∪ corners = G := by
    ext C
    by_cases hC : HitsBothWalls A C <;> simp [ordinary, corners, hC]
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
  have hNest (C : HalfOpenLatticeBox 2) (hc : C ∈ G) : C.IsNestedIn A := by
    apply HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset (fun j => ((hCells C hc).1 j).2.2.1)
    intro u hu
    have hg := Finset.mem_biUnion.mpr ⟨C, hc, hu⟩
    rw [hCover] at hg
    exact (Finset.mem_sdiff.mp hg).1
  have hExact : G.biUnion prism = prism A \ I.biUnion (fun i => prism (reserve i)) := by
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
  refine ⟨ordinary, corners, wallCorner_count_le A corners (fun C hc => (Finset.mem_filter.mp hc).2)
    (fun C hc j => ((hCells C (hCornerSub hc)).1 j).2.2.1)
    (fun _ hc _ hd hn => hPair (hCornerSub hc) (hCornerSub hd) hn), ?_,
    hUnion.symm ▸ hPairPrism, hDistinct, hUnion.symm ▸ hExact, ?_⟩
  · intro C hc
    have hCell := (hCells C (hCornerSub hc)).1
    have hCorner := (Finset.mem_filter.mp hc).2
    have hS (j : Fin 2) :
        C.lower j = A.lower j ∧ C.upper j = B.lower j + (mesh : ℤ) ∨
        C.upper j = A.upper j ∧ C.lower j = B.upper j - (mesh : ℤ) := by
      have hInner := insetPhaseCapCuts_inner A B phase mesh j (hInset j) (hPhase j) (hWidth j)
      have hw := hWidth j
      have hGapWalls := hInset j
      have hwC := (hCell j).2.2.1
      have hPos : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMesh
      push_cast at hw
      rcases hCorner j with hl | hu
      · have hb : C.upper j ≤ B.lower j + (mesh : ℤ) := by
          rcases hCell.level_outside hInner.1 with ho | ho <;> omega
        have hUp := (Finset.mem_filter.mp (hCell j).2.1).2
        rcases hUp with hUp | hUp | hUp <;> first | exact Or.inl ⟨hl, by omega⟩ | omega
      · have hb : B.upper j - (mesh : ℤ) ≤ C.lower j := by
          rcases hCell.level_outside hInner.2 with ho | ho <;> omega
        have hLo := (Finset.mem_filter.mp (hCell j).1).2
        rcases hLo with hLo | hLo | hLo <;> first | exact Or.inr ⟨hu, by omega⟩ | omega
    have hF (j : Fin 2) : ∃ u : ℤ,
        C.lower j ≤ u ∧ B.lower j ≤ u ∧ u + (mesh : ℤ) ≤ C.upper j ∧ u + (mesh : ℤ) ≤ B.upper j := by
      have hW := hWidth j
      have hI := hInset j
      push_cast at hW
      rcases hS j with h | h
      · exact ⟨B.lower j, by omega, le_rfl, h.2.ge, by omega⟩
      · exact ⟨B.upper j - (mesh : ℤ), h.2.le, by omega, by omega, by omega⟩
    choose lo hLC hLB hUC hUB using hF
    let F : HalfOpenLatticeBox 2 := ⟨lo, fun j => lo j + (mesh : ℤ)⟩
    refine ⟨hCell, fun j => ⟨hCorner j, (hCells C (hCornerSub hc)).2 j, ?_⟩,
      F, fun j => ⟨hLC j, le_add_of_nonneg_right (Int.natCast_nonneg _), hUC j⟩,
      fun j => ⟨hLB j, le_add_of_nonneg_right (Int.natCast_nonneg _), hUB j⟩, fun j => by simp [F]⟩
    have h := hNear j
    push_cast at h ⊢
    rcases hS j with ⟨hl, hu⟩ | ⟨hu, hl⟩ <;> omega
  apply FiniteRegionTiling.biUnion ordinary prism
    (fun _ hc _ hd hn => hPairPrism (hOrdSub hc) (hOrdSub hd) hn)
  intro C hc
  have hn := hNest C (hOrdSub hc)
  obtain ⟨j, hj⟩ : ∃ j, C.lower j ≠ A.lower j ∧ C.upper j ≠ A.upper j := by
    have h := (Finset.mem_filter.mp hc).2
    unfold HitsBothWalls at h
    push Not at h
    exact h
  have hGrid := (hCells C (hOrdSub hc)).1
  have hLo := (hGrid j).2.2.1
  have hPL := wallTrimmedGridCut_phase_of_inside _ _ _ _ _ (Finset.mem_filter.mp (hGrid j).1).1
    ((hn j).1.lt_of_ne (Ne.symm hj.1)) (hLo.trans_le (hn j).2.2)
  have hPU := wallTrimmedGridCut_phase_of_inside _ _ _ _ _ (Finset.mem_filter.mp (hGrid j).2.1).1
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
