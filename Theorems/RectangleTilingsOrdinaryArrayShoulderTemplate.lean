import Theorems.RectangleTilingsOrdinaryArrayRoomClearance
import Theorems.RectangleTilingsCapRoomTemplate
import Theorems.RectangleTilingsCapShoulderStretch
import Theorems.RectangleTilingsSparsePaletteSeparation
import Theorems.RectangleTilingsWallProtectedStretchedCover

/-! Wide shoulders for the exact finite cohort array without altering its surrounding marked cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

/-- A whole-period shoulder has zero net charge for the auxiliary
palette, with the literal atom inside the shoulder left unchanged. -/
theorem HalfOpenLatticeBox.paletteHalo_charge_eq_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    (R : HalfOpenLatticeBox 3) (w : ℕ) (hw : (period : ℕ) ∣ w)
    (hR : ∀ j, R.lower j ≤ R.upper j) :
    finiteRegionCharge Q (paletteHalo R w).finsetCells = finiteRegionCharge Q R.finsetCells := by
  let O := paletteHalo R w
  have hw0 : (w : ℤ) ≡ 0 [ZMOD (period : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hw)
  have hO (j : Fin 3) : O.lower j ≤ O.upper j := by
    change R.lower j - (w : ℤ) ≤ R.upper j + (w : ℤ)
    have h := hR j
    have h := Int.natCast_nonneg w
    omega
  have hLo (j : Fin 3) : O.lower j ≡ R.lower j [ZMOD (period : ℤ)] := by
    change R.lower j - (w : ℤ) ≡ R.lower j [ZMOD (period : ℤ)]
    simpa only [sub_zero] using (Int.ModEq.refl (R.lower j)).sub hw0
  have hHi (j : Fin 3) : O.upper j ≡ R.upper j [ZMOD (period : ℤ)] := by
    change R.upper j + (w : ℤ) ≡ R.upper j [ZMOD (period : ℤ)]
    simpa only [add_zero] using (Int.ModEq.refl (R.upper j)).add hw0
  have hLength (j : Fin 3) : Nat.ModEq (period : ℕ) (latticeBoxSideLengths O j) (latticeBoxSideLengths R j) := by
    apply Int.natCast_modEq_iff.mp
    change (((O.upper j - O.lower j).toNat : ℕ) : ℤ) ≡ (((R.upper j - R.lower j).toNat : ℕ) : ℤ) [ZMOD (period : ℤ)]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hO j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hR j))]
    exact (hHi j).sub (hLo j)
  have h := hQ.finiteRegionCharge_eq_of_box_modEq_three period hPeriod
    O.lower R.lower (latticeBoxSideLengths O) (latticeBoxSideLengths R) hLo hLength
  rwa [runGeometryBox_sideLengths_eq O hO, runGeometryBox_sideLengths_eq R hR] at h

/-- Enlarging all array holes by disjoint whole-period shoulders
preserves the zero-charge test of the existing native auxiliary solver. -/
theorem finiteRegionCharge_sdiff_paletteHalos_eq_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {ι : Type} (I : Finset ι) (U : Finset (Site 3)) (F : ι → HalfOpenLatticeBox 3)
    (w : ℕ) (hw : (period : ℕ) ∣ w) (hF : ∀ p ∈ I, ∀ j, (F p).lower j ≤ (F p).upper j)
    (hSub : ∀ p ∈ I, (paletteHalo (F p) w).finsetCells ⊆ U)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (paletteHalo (F p) w).finsetCells)) :
    finiteRegionCharge Q (U \ I.biUnion (fun p => (paletteHalo (F p) w).finsetCells)) =
      finiteRegionCharge Q (U \ I.biUnion (fun p => (F p).finsetCells)) := by
  classical
  have hInside (p : ι) : (F p).finsetCells ⊆ (paletteHalo (F p) w).finsetCells := by
    intro x hx
    apply ((paletteHalo (F p) w).mem_finsetCells_iff x).mpr
    intro j
    have hx' := ((F p).mem_finsetCells_iff x).mp hx j
    have hw' := Int.natCast_nonneg w
    simp only [paletteHalo]
    omega
  have hFin (p : ι) (hp : p ∈ I) := (hInside p).trans (hSub p hp)
  have hPair : (I : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells) := by
    intro p hp q hq hn
    exact (hDis hp hq hn).mono (hInside p) (hInside q)
  have hCharge :
      finiteRegionCharge Q (I.biUnion (fun p => (paletteHalo (F p) w).finsetCells)) =
        finiteRegionCharge Q (I.biUnion (fun p => (F p).finsetCells)) := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hDis, Finset.sum_biUnion hPair]
    exact Finset.sum_congr rfl (fun p hp => HalfOpenLatticeBox.paletteHalo_charge_eq_three
      hQ period hPeriod (F p) w hw (hF p hp))
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hSub),
    finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hFin), hCharge]

/-- Lift the compact post-cut cover of a cohort past its wide array
shoulders. Every structural chart box is recovered exactly. -/
theorem AuxiliaryBasePrimitiveCover.exists_cohortShoulder_readback
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {M transverse bound reserve narrow wide : ℕ}
    (smallA A : HalfOpenLatticeBox 3)
    (smallChart chart : ι → HalfOpenLatticeBox 3) (smallAtom : κ → HalfOpenLatticeBox 3)
    (f : Fin 3 → ℤ → ℤ) (hMono : ∀ j, StrictMono (f j))
    (hPhase : ∀ j x, f j x ≡ x [ZMOD (M : ℤ)])
    (hBase : stretchedLatticeBox f smallA = A)
    (hChart : ∀ p, stretchedLatticeBox f (smallChart p) = chart p)
    (hLeft : ∀ j, f j (smallA.lower j) + (reserve : ℤ) ≤ f j (smallA.lower j + 1))
    (hRight : ∀ j, f j (smallA.upper j - 1) + (reserve : ℤ) ≤ f j (smallA.upper j))
    (hShoulder : ∀ p j,
      f j ((smallAtom p).lower j - (narrow : ℤ)) = f j ((smallAtom p).lower j) - (wide : ℤ) ∧
      f j ((smallAtom p).upper j + (narrow : ℤ)) = f j ((smallAtom p).upper j) + (wide : ℤ))
    (hSub : (Finset.univ.biUnion fun p => (smallChart p).finsetCells) ⊆ smallA.finsetCells)
    (hTransverse : 0 < transverse) :
    let small := (Finset.univ.biUnion fun p => (smallChart p).finsetCells) \
      Finset.univ.biUnion (fun p => (paletteHalo (smallAtom p) narrow).finsetCells)
    let actual := (Finset.univ.biUnion fun p => (chart p).finsetCells) \
      Finset.univ.biUnion (fun p => (paletteHalo (stretchedLatticeBox f (smallAtom p)) wide).finsetCells)
    AuxiliaryBasePrimitiveCover M transverse bound small →
    ∃ H : AuxiliaryBasePrimitiveCover M transverse bound actual,
      ∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
        (H.box p).NormalContactWidth A (H.normal p) reserve := by
  intro small actual cover
  have hShoulder' (p : κ) :
      stretchedLatticeBox f (paletteHalo (smallAtom p) narrow) =
        paletteHalo (stretchedLatticeBox f (smallAtom p)) wide := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact (hShoulder p j).1
    · exact (hShoulder p j).2
  have hOuter :
      stretchRegion f (Finset.univ.biUnion fun p => (smallChart p).finsetCells) =
        Finset.univ.biUnion fun p => (chart p).finsetCells := by
    rw [stretchRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    rw [stretchRegion_box f hMono, hChart p]
  have hCut :
      stretchRegion f (Finset.univ.biUnion fun p => (paletteHalo (smallAtom p) narrow).finsetCells) =
        Finset.univ.biUnion fun p => (paletteHalo (stretchedLatticeBox f (smallAtom p)) wide).finsetCells := by
    rw [stretchRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    rw [stretchRegion_box f hMono, hShoulder' p]
  have hEq : stretchRegion f small = actual := by
    dsimp only [small, actual]
    rw [stretchRegion_sdiff f hMono, hOuter, hCut]
  obtain ⟨H, hH⟩ := cover.exists_stretch_with_wallMargins hTransverse smallA
    (Finset.sdiff_subset.trans hSub) f hMono hPhase reserve hLeft hRight
  rw [hBase] at hH
  exact ⟨H.castRegion hEq, hH⟩

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

open scoped BigOperators

/-- Restore the actual atoms after stretching only their adjacent
shoulders. Their anchored tile, height, and period charge are literal. -/
theorem exists_stretchedLiteralAtoms
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {compact room : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input compact scale gap front bound)
    (hScale : Nat.ModEq (M : ℕ) scale 1)
    (f : Fin 3 → ℤ → ℤ) (hMono : ∀ j, StrictMono (f j))
    (hPhase : ∀ j x, f j x ≡ x [ZMOD (M : ℤ)])
    (hRoom : (stretchedLatticeBox f compact).IsNestedIn room)
    (hWidth : ∀ p j, let R := arrayFootprint movie (X.array p) scale
      f j (R.upper j) - f j (R.lower j) = R.upper j - R.lower j) :
    ∃ Y : PhysicalCohortArrayPattern P M movie input room scale gap front bound,
      ∃ hCount : Y.count = X.count,
        ∀ p, arrayFootprint movie (Y.array p) scale =
          stretchedLatticeBox f (arrayFootprint movie (X.array (Fin.cast hCount p)) scale) := by
  classical
  let old (p : Fin X.count) := arrayFootprint movie (X.array p) scale
  let moved (p : Fin X.count) : Atom P := { X.array p with anchor := fun j => f j ((old p).lower j) }
  let new (p : Fin X.count) := arrayFootprint movie (moved p) scale
  have hNew (p : Fin X.count) : new p = stretchedLatticeBox f (old p) := by
    apply HalfOpenLatticeBox.ext
    · rfl
    · funext j
      have ho := arrayFootprint_width movie (X.array p) scale j
      have hn := arrayFootprint_width movie (moved p) scale j
      have hf := hWidth p j
      change (old p).upper j - (old p).lower j = _ at ho
      change (new p).upper j - f j ((old p).lower j) = _ at hn
      change f j ((old p).upper j) - f j ((old p).lower j) = (old p).upper j - (old p).lower j at hf
      change (new p).upper j = f j ((old p).upper j)
      exact (sub_left_inj).mp (hn.trans (ho.symm.trans hf.symm))
  have hMargins (p : Fin X.count) (j : Fin 3) :
      room.lower j + (gap : ℤ) ≤ (new p).lower j ∧ (new p).upper j + (gap : ℤ) ≤ room.upper j := by
    rw [hNew p]
    obtain ⟨hl, hu⟩ := X.clearance p j
    change compact.lower j + (gap : ℤ) ≤ (old p).lower j at hl
    change (old p).upper j + (gap : ℤ) ≤ compact.upper j at hu
    have hn := Int.natCast_nonneg gap
    have hL := intervalLength_le_of_strictMono _ (hMono j)
      ((le_add_of_nonneg_right hn).trans hl)
    have hU := intervalLength_le_of_strictMono _ (hMono j)
      ((le_add_of_nonneg_right hn).trans hu)
    have hR := hRoom j
    change room.lower j ≤ f j (compact.lower j) ∧ _ ∧ f j (compact.upper j) ≤ room.upper j at hR
    change room.lower j + (gap : ℤ) ≤ f j ((old p).lower j) ∧ f j ((old p).upper j) + (gap : ℤ) ≤ room.upper j
    exact ⟨by omega, by omega⟩
  have hPair (p q : Fin X.count) (hn : p ≠ q) : (new p).SeparatedBy (new q) (gap : ℤ) := by
    obtain ⟨j, hp | hp⟩ := X.separated p q hn
    · have h0 := Int.natCast_nonneg gap
      have hWidth := intervalLength_le_of_strictMono _ (hMono j) ((le_add_of_nonneg_right h0).trans hp)
      rw [hNew p, hNew q]
      refine ⟨j, Or.inl ?_⟩
      change f j ((old p).upper j) + (gap : ℤ) ≤ f j ((old q).lower j)
      change (old p).upper j + (gap : ℤ) ≤ (old q).lower j at hp
      change (old q).lower j - (old p).upper j ≤ f j ((old q).lower j) - f j ((old p).upper j) at hWidth
      omega
    · have h0 := Int.natCast_nonneg gap
      have hWidth := intervalLength_le_of_strictMono _ (hMono j) ((le_add_of_nonneg_right h0).trans hp)
      rw [hNew p, hNew q]
      refine ⟨j, Or.inr ?_⟩
      change f j ((old q).upper j) + (gap : ℤ) ≤ f j ((old p).lower j)
      change (old q).upper j + (gap : ℤ) ≤ (old p).lower j at hp
      change (old p).lower j - (old q).upper j ≤ f j ((old p).lower j) - f j ((old q).upper j) at hWidth
      omega
  have hDis (R : Fin X.count → HalfOpenLatticeBox 3)
      (h : ∀ p q, p ≠ q → (R p).SeparatedBy (R q) (gap : ℤ)) :
      (↑(Finset.univ : Finset (Fin X.count)) : Set (Fin X.count)).PairwiseDisjoint (fun p => (R p).finsetCells) :=
    fun p _ q _ hn => (h p q hn).disjoint_finsetCells (Int.natCast_nonneg gap)
  have hSum : finiteRegionCharge (periodPalette M) (Finset.univ.biUnion fun p => (new p).finsetCells) =
      finiteRegionCharge (periodPalette M) X.region := by
    unfold finiteRegionCharge PhysicalCohortArrayPattern.region
    rw [Finset.sum_biUnion (hDis new hPair), Finset.sum_biUnion (hDis old X.separated)]
    apply Finset.sum_congr rfl
    intro p _
    change finiteRegionCharge (periodPalette M) (new p).finsetCells =
      finiteRegionCharge (periodPalette M) (old p).finsetCells
    rw [show new p = arrayFootprint movie (moved p) scale from rfl,
      show old p = arrayFootprint movie (X.array p) scale from rfl,
      arrayFootprint_charge M movie (moved p) scale hScale,
      arrayFootprint_charge M movie (X.array p) scale hScale]
    exact footprintCharge_anchor_congr M movie (X.array p) _ (fun j => hPhase j ((old p).lower j))
  let Y : PhysicalCohortArrayPattern P M movie input room scale gap front bound :=
    ⟨X.count, X.count_le, moved, X.height, hMargins, hPair,
      FiniteRegionTiling.biUnion _ _ (hDis new hPair) (fun p _ => arrayFootprint_positive movie (moved p) scale),
      hSum.trans X.periodCharge⟩
  exact ⟨Y, rfl, hNew⟩

/-- Preserve all old native and network cuts and the finite literal birth
array. In the compressed chart every shoulder has one auxiliary period, while the
same interval in the real room has the prescribed larger period width. -/
theorem exists_shoulderTemplate
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {old : HalfOpenLatticeBox 3} {scale oldGap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input old scale oldGap front bound)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hScale : Nat.ModEq (M : ℕ) scale 1)
    (hScalePos : 0 < scale)
    (room : HalfOpenLatticeBox 3) (levels : Fin 3 → Finset ℤ) (N floor gap W : ℕ) (period : ℕ+)
    (hLevels : ∀ j, (levels j).card ≤ N) (hGap : 2 * (period : ℕ) < gap)
    (hW : (period : ℕ) ≤ W) (hPeriod : (period : ℕ) ∣ W) :
    let keep := max floor (footprintPackingWidth (M : ℕ) scale gap bound)
    let growth := 2 * bound * (W - (period : ℕ))
    (∀ j, (capRoomTemplateWidth (period : ℕ) keep N growth : ℤ) ≤ room.upper j - room.lower j) →
    ∃ lo hi : Site 3,
    ∃ C : ∀ j, FiniteCutCompression (insert (lo j) (insert (hi j) (levels j))) period keep,
    ∃ g : Fin 3 → ℤ → ℤ,
    let compact := compressCutBox C ⟨lo, hi⟩
    ∃ Y : PhysicalCohortArrayPattern P M movie input compact scale gap front bound,
      Y.count = X.count ∧
      (∀ j, StrictMono (g j)) ∧ (∀ j u, g j u ≡ u [ZMOD (period : ℤ)]) ∧
      (∀ j u, u ∈ levels j → g j ((C j).compressed u) = u) ∧
      (∀ j, g j (compact.lower j) = lo j ∧ g j (compact.upper j) = hi j) ∧
      (∀ j, room.lower j ≤ lo j ∧ lo j < hi j ∧ hi j ≤ room.upper j) ∧
      ∀ p j, let F := arrayFootprint movie (Y.array p) scale
        g j (F.upper j) - g j (F.lower j) = F.upper j - F.lower j ∧
        g j (F.lower j - (period : ℤ)) = g j (F.lower j) - (W : ℤ) ∧
        g j (F.upper j + (period : ℤ)) = g j (F.upper j) + (W : ℤ) := by
  classical
  intro keep growth hRoom
  have hKeep : 0 < keep := by
    apply lt_of_lt_of_le _ (le_max_right floor _)
    unfold footprintPackingWidth
    exact M.pos.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  obtain ⟨lo, hi, C, hNest, hSmall, hAvoid, hEdge, hExtra⟩ :=
    exists_capRoomTemplate period keep N growth hKeep levels hLevels room hRoom
  let compact := compressCutBox C (⟨lo, hi⟩ : HalfOpenLatticeBox 3)
  have hCompact (j : Fin 3) : compact.lower j < compact.upper j := by
    have h := hSmall j
    have hp := Int.natCast_pos.mpr hKeep
    change (keep : ℤ) ≤ compact.upper j - compact.lower j at h
    omega
  have hPacking (j : Fin 3) : (footprintPackingWidth (M : ℕ) scale gap X.count : ℤ) ≤
      compact.upper j - compact.lower j :=
    (Int.ofNat_le.mpr ((footprintPackingWidth_mono (M : ℕ) scale gap X.count_le).trans
      (le_max_right floor _))).trans (hSmall j)
  obtain ⟨Y, hY, _, hOrder⟩ := X.exists_diagonal_relocation hM hScale compact gap hPacking
  let F (p : Fin Y.count) := arrayFootprint movie (Y.array p) scale
  let f (j : Fin 3) := (C j).stretch
  have hGap' : 2 * (period : ℤ) < (gap : ℤ) := by exact_mod_cast hGap
  have hIn (p : Fin Y.count) (j : Fin 3) :
      compact.lower j < (F p).lower j - (period : ℤ) ∧ (F p).upper j + (period : ℤ) < compact.upper j := by
    have h := Y.clearance p j
    change compact.lower j + (gap : ℤ) ≤ (F p).lower j ∧
      (F p).upper j + (gap : ℤ) ≤ compact.upper j at h
    have hm := Int.natCast_nonneg (period : ℕ)
    exact ⟨by omega, by omega⟩
  have hPos (p : Fin Y.count) (j : Fin 3) : (F p).lower j < (F p).upper j := by
    exact sub_pos.mp (by
      change 0 < (arrayFootprint movie (Y.array p) scale).upper j -
        (arrayFootprint movie (Y.array p) scale).lower j
      rw [arrayFootprint_width]
      exact Int.natCast_pos.mpr (Nat.mul_pos hScalePos (deleteAxisBox movie (Y.array p).tile.val j).pos))
  have hPar (p q : Fin Y.count) (hpq : p.val < q.val) (j : Fin 3) :
      (F p).upper j + (period : ℤ) ≤ (F q).lower j - (period : ℤ) := by
    have h := hOrder p q hpq j
    change (F p).upper j + (gap : ℤ) ≤ (F q).lower j at h
    omega
  have hGrowth (j : Fin 3) :
      (2 * (Y.count : ℤ)) * ((W : ℤ) - (period : ℤ)) ≤
        f j (compact.upper j) - f j (compact.lower j) - (compact.upper j - compact.lower j) := by
    rw [show f j (compact.upper j) = hi j from (hEdge j).2,
      show f j (compact.lower j) = lo j from (hEdge j).1]
    apply le_trans _ (hExtra j)
    dsimp only [growth]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hW]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr Y.count_le) (by decide))
      (sub_nonneg.mpr (Int.ofNat_le.mpr hW))
  have hDiv : (period : ℤ) ∣ (W : ℤ) - (period : ℤ) := dvd_sub (Int.natCast_dvd_natCast.mpr hPeriod) (dvd_refl _)
  obtain ⟨g, hg, hGPhase, hGEdge, hGrow⟩ :=
    exists_extendingDiagonalCapShoulder period Y.count F compact.lower compact.upper hCompact f
      (fun j => (C j).mono) (fun j => (C j).phase) (period : ℤ) (W : ℤ) (Int.natCast_pos.mpr period.pos)
      (Int.ofNat_le.mpr hW) hDiv hIn hPos hPar hGrowth
  refine ⟨lo, hi, C, g, Y, hY, hg, hGPhase, ?_, ?_, ?_, hGrow⟩
  · intro j u hu
    rw [hGEdge j _ (hAvoid j u hu)]
    exact (C j).recovers _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
  · intro j
    exact ⟨(hGEdge j _ (Or.inl le_rfl)).trans (hEdge j).1,
      (hGEdge j _ (Or.inr le_rfl)).trans (hEdge j).2⟩
  · intro j
    refine ⟨(hNest j).1, ?_, (hNest j).2.2⟩
    calc
      lo j = f j (compact.lower j) := (hEdge j).1.symm
      _ < f j (compact.upper j) := (C j).mono (hCompact j)
      _ = hi j := (hEdge j).2

end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern
