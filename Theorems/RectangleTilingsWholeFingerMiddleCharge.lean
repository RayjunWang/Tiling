import Theorems.RectangleTilingsWholeFingerCapReadback
import Theorems.RectangleTilingsPhaseCollectorAssembly

/-! The actual selected middle wrapper is neutral, including whole cap fingers. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

private theorem whole_min_phase (M : ℕ) (x y phase : ℤ)
    (hx : x ≡ phase [ZMOD (M : ℤ)]) (hy : y ≡ phase [ZMOD (M : ℤ)]) :
    min x y ≡ phase [ZMOD (M : ℤ)] := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private theorem whole_max_phase (M : ℕ) (x y phase : ℤ)
    (hx : x ≡ phase [ZMOD (M : ℤ)]) (hy : y ≡ phase [ZMOD (M : ℤ)]) :
    max x y ≡ phase [ZMOD (M : ℤ)] := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

theorem PrivateWrapper.cell_clipped_normal_phases {κ : Type} [Fintype κ]
    (M a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ)
    (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right spineY lo hi phase : ℤ)
    (hSource : ∀ i, max lo (start i) ≡ phase [ZMOD (M : ℤ)] ∧
      min hi (start i + (height i : ℤ)) ≡ phase [ZMOD (M : ℤ)])
    (hLevel : lo ≤ level) (hFinish : level + (length : ℤ) ≤ hi)
    (hPhase : level ≡ phase [ZMOD (M : ℤ)])
    (hEndPhase : level + (length : ℤ) ≡ phase [ZMOD (M : ℤ)]) :
    ∀ v, max lo ((PrivateWrapper.cell a T q y start height level length left right spineY v).lower 0)
        ≡ phase [ZMOD (M : ℤ)] ∧
      min hi ((PrivateWrapper.cell a T q y start height level length left right spineY v).upper 0)
        ≡ phase [ZMOD (M : ℤ)] := by
  intro v
  cases v with
  | inl p => exact hSource p.1
  | inr v =>
    cases v with
    | inl i =>
      have he : PrivateWrapper.columnStart start level i +
          (PrivateWrapper.columnHeight start height level length i : ℤ) =
          max (start i + (height i : ℤ)) (level + (length : ℤ)) := by
        rw [PrivateWrapper.columnHeight_cast]
        dsimp [PrivateWrapper.columnFinish]
        omega
      change max lo (min (start i) level) ≡ phase [ZMOD (M : ℤ)] ∧
        min hi (PrivateWrapper.columnStart start level i +
          (PrivateWrapper.columnHeight start height level length i : ℤ)) ≡ phase [ZMOD (M : ℤ)]
      rw [he, max_min_distrib_left, max_eq_right hLevel, min_max_distrib_left, min_eq_right hFinish]
      exact ⟨whole_min_phase _ _ _ _ (hSource i).1 hPhase,
        whole_max_phase _ _ _ _ (hSource i).2 hEndPhase⟩
    | inr v =>
      cases v <;>
        change max lo level ≡ phase [ZMOD (M : ℤ)] ∧
          min hi (level + (length : ℤ)) ≡ phase [ZMOD (M : ℤ)] <;>
        simpa only [max_eq_right hLevel, min_eq_right hFinish] using And.intro hPhase hEndPhase

open SparseDetours TerminalEscapes TerminalEscapePartition

/-- Neutrality of the chosen actual middle is proved from its cells.
Whole cap-straddling sources are clipped only for this charge calculation;
the old physical holes are still subtracted as whole sets in the final join. -/
theorem RawWholeFingerGeometry.middle_charge_zero {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    (hLength : (mesh : ℕ) ≤ length) (hGap : (mesh : ℕ) ≤ gap)
    {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (hPeriod : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ normalPeriod)
    (hPeriodMesh : normalPeriod ∣ (mesh : ℕ)) :
    finiteRegionCharge P
      ((PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
        level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
        (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY).filter
          fun u => lo ≤ u 0 ∧ u 0 < hi) = 0 := by
  classical
  let T := nativeRoomBase room
  let start := nativeRoomStart room
  let height := nativeRoomHeight room
  let left := PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin
  let right := PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin
  let C := PrivateWrapper.cell mesh T q y start height level length left right spineY
  let clip := fun v => phaseNormalClip (C v) 0 lo hi
  have hLevel : lo ≤ level := by have hh := S.commonLower; omega
  have hFinish : level + (length : ℤ) ≤ hi := by have hh := S.commonUpper; omega
  have hEnds (i : κ) : start i + (height i : ℤ) = (room i).upper 0 := by
    change nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = _
    rw [G.source_height_cast]
    dsimp [nativeRoomStart]
    omega
  have hSource (i : κ) : max lo (start i) ≡ phase [ZMOD (normalPeriod : ℤ)] ∧
      min hi (start i + (height i : ℤ)) ≡ phase [ZMOD (normalPeriod : ℤ)] := by
    rw [hEnds i]
    exact ⟨G.innerLower i, G.innerUpper i⟩
  have hDiv : (normalPeriod : ℤ) ∣ (mesh : ℤ) := Int.natCast_dvd_natCast.mpr hPeriodMesh
  have hPhase := PrivateWrapper.cell_clipped_normal_phases normalPeriod mesh T q y start height level length left right
    spineY lo hi phase hSource hLevel hFinish (S.commonPhase.of_dvd hDiv) (S.commonEndPhase.of_dvd hDiv)
  have hWidth : (mesh : ℤ) ≤ right - left := by
    have hh := S.columnRoom 0
    dsimp [left, right, PrivateWrapper.leftEdge, PrivateWrapper.rightEdge]
    omega
  have hY (i : κ) : q i 1 + (mesh : ℤ) + mesh ≤ spineY ∨ spineY + (mesh : ℤ) + mesh ≤ q i 1 := by
    have hh := S.spineColumns i
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hCoreFat := PrivateColumnComb.cells_fat mesh q (PrivateWrapper.columnStart start level)
    (PrivateWrapper.columnHeight start height level length) level length left right spineY hLength
    (PrivateWrapper.column_contains_common start height level length) hWidth hY
  have hOrdered (v : PrivateWrapper.Index mesh T q y) (j : Fin 3) : (clip v).lower j ≤ (clip v).upper j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · change max lo ((C v).lower 0) ≤ min hi ((C v).upper 0)
      cases v with
      | inl p =>
        have hh := G.innerDepth p.1
        change max lo (start p.1) ≤ min hi (start p.1 + (height p.1 : ℤ))
        rw [hEnds p.1]
        change max lo ((room p.1).lower 0) ≤ min hi ((room p.1).upper 0)
        omega
      | inr v =>
        cases v with
        | inl i =>
          have hh := PrivateWrapper.column_contains_common start height level length i
          change max lo (PrivateWrapper.columnStart start level i) ≤
            min hi (PrivateWrapper.columnStart start level i +
              (PrivateWrapper.columnHeight start height level length i : ℤ))
          have hc : level ≤ level + (length : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
          exact (max_le hLevel hh.1).trans (hc.trans (le_min hFinish hh.2))
        | inr v =>
          cases v <;>
            change max lo level ≤ min hi (level + (length : ℤ)) <;>
            rw [max_eq_right hLevel, min_eq_right hFinish] <;> omega
    · change (C v).lower k.succ ≤ (C v).upper k.succ
      cases v with
      | inl p =>
        exact ((mem_live _ _ _ _ _).mp (Finset.mem_erase.mp p.2.property).2 k).le
      | inr v =>
        have hh := hCoreFat v k.succ
        change (PrivateColumnComb.cell mesh q (PrivateWrapper.columnStart start level)
          (PrivateWrapper.columnHeight start height level length) level length left right spineY v).lower k.succ ≤
          (PrivateColumnComb.cell mesh q (PrivateWrapper.columnStart start level)
          (PrivateWrapper.columnHeight start height level length) level length left right spineY v).upper k.succ
        omega
  have hDisjoint := S.cells_disjoint (fun i j => (G.inside i j.succ).2.1)
  have hClipPair : ((Finset.univ : Finset (PrivateWrapper.Index mesh T q y)) : Set _).PairwiseDisjoint
      (fun v => (clip v).finsetCells) := by
    intro v _ w _ hne
    apply Finset.disjoint_left.mpr
    intro u hu hw
    exact Finset.disjoint_left.mp (hDisjoint hne)
      ((mem_phaseNormalClip (C v) 0 lo hi u).mp hu).1 ((mem_phaseNormalClip (C w) 0 lo hi u).mp hw).1
  have hExact := phaseNormalClip_biUnion (Finset.univ : Finset (PrivateWrapper.Index mesh T q y)) C 0 lo hi
  change finiteRegionCharge P ((Finset.univ.biUnion fun v => (C v).finsetCells).filter
    fun u => lo ≤ u 0 ∧ u 0 < hi) = 0
  rw [← hExact]
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hClipPair]
  apply Finset.sum_eq_zero
  intro v _
  change finiteRegionCharge P (clip v).finsetCells = 0
  apply hP.finiteRegionCharge_periodicSide_three normalPeriod hPeriod (clip v) (hOrdered v) 0
  exact Int.modEq_iff_dvd.mp ((hPhase v).1.trans (hPhase v).2.symm)

end ContinuousRectangleTilings
