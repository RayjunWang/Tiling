import Theorems.RectangleTilingsCapArrayChartPrimitives
import Theorems.RectangleTilingsJointCollaredCap
import Theorems.RectangleTilingsLiteralProtectedTopPorts
import Theorems.RectangleTilingsMixedCapPrimitiveBoundary
import Theorems.RectangleTilingsAuxiliaryNormalWallSplit

/-! Compile the literal arrays and the mixed cap collars in one protected outlet family. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_jointChartCapOpenPorts_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor pad : ℕ) (hPad : 0 < pad) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ C minScale capHeight : ℕ, ∃ radius : ℤ, 0 < C ∧ floor ≤ C ∧ 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound chartCount arrayGap : ℕ, ∃ room fat clearance arrayBound portBound : ℕ,
      0 < fat ∧ arrayGap ≤ clearance ∧
      ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3),
      I.card ≤ countBound → (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
      (∀ p ∈ I, ∀ j, (pad : ℤ) ≤ (E p).upper j - (E p).lower j) →
      (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
      let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
      let physical := I.biUnion fun p => (F p).finsetCells
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
      ∀ (A : ExteriorFatChart fat core) (mark : Fin A.count) (cell : HalfOpenLatticeBox 3),
      A.count ≤ chartCount → cell.IsNestedIn (A.cell mark) →
      (∀ j, (room : ℤ) ≤ cell.upper j - cell.lower j) →
      ∀ (start : ℤ) (height : ℕ) (space : ℤ), capHeight ≤ height →
      (hCollars : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)) →
      (∀ (q : ↥I) (p : Fin (hCollars q).count), let j := (hCollars q).normal p
        (pad : ℤ) ≤ ((hCollars q).box p).upper j - ((hCollars q).box p).lower j ∧
        B.lower j + (pad : ℤ) ≤ ((hCollars q).box p).lower j ∧
        ((hCollars q).box p).upper j + (pad : ℤ) ≤ B.upper j) →
      (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
      ∃ k ≤ arrayBound, ∃ a : Fin k → Atom P,
      ∃ U : Finset (Site 4), ∃ S : LiteralMoviePorts M movie (start + (height : ℤ))
        (C + (M : ℕ)) portBound true U,
        let H (p : Fin k) := arrayFootprint movie (a p) scale
        let arrayBase := Finset.univ.biUnion fun p => (H p).finsetCells
        let incoming := extrudedRegion movie start height arrayBase
        let body := extrudedRegion movie start height (B.finsetCells \ physical)
        (∀ p, (a p).height = height) ∧
        (∀ p j, cell.lower j + (clearance : ℤ) ≤ (H p).lower j ∧
          (H p).upper j + (clearance : ℤ) ≤ cell.upper j) ∧
        Pairwise (fun p q => (H p).SeparatedBy (H q) (clearance : ℤ)) ∧
        arrayBase ⊆ core ∧
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (F q) space) ∧
        (∀ p (q : ↥I), (hCollars q).count = 0 → (S.footprint p).SeparatedBy (E q.val) 0) ∧
        (∀ p j, movie.succAbove j = S.normal p →
          ((S.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (S.footprint p).lower j - B.lower j) ∧
          ((S.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (S.footprint p).upper j)) ∧
        Disjoint incoming U ∧ incoming ∪ U ⊆ body ∧
        FiniteRegionTiling P (body \ (incoming ∪ U)) ∧
        (∀ p j, movie.succAbove j ≠ S.normal p →
          B.lower j + guard ≤ (S.footprint p).lower j ∧
          (S.footprint p).upper j + guard ≤ B.upper j) ∧
        (∀ p j, movie.succAbove j = S.normal p →
          (pad : ℤ) ≤ (S.footprint p).upper j - (S.footprint p).lower j ∧
          ((pad : ℤ) ≤ (S.footprint p).lower j - B.lower j ∨
            (pad : ℤ) ≤ B.upper j - (S.footprint p).upper j)) := by
  classical
  obtain ⟨C, minimum, radius, hC, hFloor, hRadius, joint⟩ :=
    hP.exists_jointCollaredCapExports_four M hM floor guard hGuard
  let primitiveNeed := (2 * radius + (M : ℤ)).toNat + 1
  let width := max pad primitiveNeed
  have hPadWidth : (pad : ℤ) ≤ width := Int.ofNat_le.mpr (le_max_left _ _)
  have hWidth : 2 * radius + (M : ℤ) < (width : ℤ) := by
    have hn : (0 : ℤ) ≤ 2 * radius + (M : ℤ) := by positivity
    have hm : (primitiveNeed : ℤ) ≤ width := Int.ofNat_le.mpr (le_max_right _ _)
    dsimp only [primitiveNeed] at hm
    rw [Nat.cast_add, Int.toNat_of_nonneg hn] at hm
    omega
  obtain ⟨minScale, hScalePos, chartFill⟩ := exists_uniform_outerCapArrayChartPrimitives_four M hM movie width
  refine ⟨C, max pad minScale, minimum, radius, hC, hFloor, hScalePos.trans_le (le_max_right _ _), hRadius, ?_⟩
  intro scale hScale hPhase countBound chartCount arrayGap
  have hScaleMin : minScale ≤ scale := (le_max_right _ _).trans hScale
  have hPadScale : pad ≤ scale := (le_max_left _ _).trans hScale
  obtain ⟨room, fat, clearance, K, limit, hFat, hArrayGap, chartFill⟩ :=
    chartFill scale hScaleMin hPhase countBound chartCount arrayGap
  refine ⟨room, fat, clearance, K, 2 * limit + 6 * countBound, hFat, hArrayGap, ?_⟩
  intro ι I B E F hCount hF hE hSep hEW hBaseSpan core physical hZero A mark cell hChart hCell hRoom start height space hHeight S hSMargin hOutside
  have hDiv (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hFSub (p : ι) (hp : p ∈ I) := (hF p hp).finsetCells_subset
  have hESub (p : ι) (hp : p ∈ I) := (hE p hp).finsetCells_subset
  have hCore : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) core = 0 :=
    cap_core_projected_zero_of_neutral_collars (hP.deleteAxisPalette movie) M hDiv I B.finsetCells
      (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) hFSub hESub hSep
      (fun p hp => (S ⟨p, hp⟩).charge) hZero
  obtain ⟨k, hk, a, hType, hGap, hApart, hArray, oldCover, hFatCover⟩ :=
    chartFill B I E hCount hE hSep hCore A mark cell hChart hCell hRoom height
  let arrayBase := Finset.univ.biUnion fun p => (arrayFootprint movie (a p) scale).finsetCells
  let H (p : Fin k) := arrayFootprint movie (a p) scale
  have hHW (p : Fin k) (j : Fin 3) : (pad : ℤ) ≤ (H p).upper j - (H p).lower j := by
    change (pad : ℤ) ≤ (arrayFootprint movie (a p) scale).upper j -
      (arrayFootprint movie (a p) scale).lower j
    rw [arrayFootprint_width]
    have hMul := Nat.mul_le_mul_left scale (deleteAxisBox movie (a p).tile.val j).pos
    simp only [Nat.mul_one] at hMul
    exact Int.ofNat_le.mpr (hPadScale.trans hMul)
  have hHCore (p : Fin k) : (H p).finsetCells ⊆ core :=
    (Finset.subset_biUnion_of_mem (fun p => (H p).finsetCells) (Finset.mem_univ p)).trans hArray
  have hHN (p : Fin k) : (H p).IsNestedIn B :=
    HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
      (fun j => sub_pos.mp ((Int.ofNat_lt.mpr hPad).trans_le (hHW p j))) ((hHCore p).trans Finset.sdiff_subset)
  have hED : ∀ q ∈ I, ∀ p : Fin k, Disjoint (E q).finsetCells (H p).finsetCells := by
    intro q hq p
    have hD : Disjoint core (I.biUnion fun q => (E q).finsetCells) := Finset.sdiff_disjoint
    exact (hD.mono (hHCore p) (Finset.subset_biUnion_of_mem (fun q => (E q).finsetCells) hq)).symm
  have hCoreMargin (p : Fin oldCover.count) (j : Fin 3) :=
    oldCover.boundaryGaps_of_inventoryComplement B I Finset.univ E H M width limit pad
      (Int.ofNat_lt.mpr hPad) hE (fun p _ => hHN p) hEW (fun p _ => hHW p) hSep
      (fun _ _ _ _ h => (hApart h).disjoint_finsetCells (Int.natCast_nonneg _))
      (fun q hq p _ => hED q hq p) (fun p j => hPadWidth.trans (hFatCover p j)) p j
  have oldWidth (p : Fin oldCover.count) :
      (pad : ℤ) ≤ (oldCover.box p).upper (oldCover.normal p) - (oldCover.box p).lower (oldCover.normal p) :=
    hPadWidth.trans (hFatCover p (oldCover.normal p))
  have hCoverRoom (j : Fin 3) :
      2 * (pad : ℤ) + 2 * max (pad : ℤ) (pad : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j := by
    rw [max_self]
    have h := hBaseSpan j
    omega
  obtain ⟨cover, _, _, hSourceWall, hSourceWidth, hSourceFar⟩ := oldCover.exists_wallSplit_with_minimum B
    M.pos (hPad.trans_le (le_max_left _ _)) hPad hPad oldWidth
    (Finset.sdiff_subset.trans Finset.sdiff_subset) hCoverRoom
    (fun p => hCoreMargin p (oldCover.normal p))
  let offset := roundUpMultiple (M : ℕ) radius
  obtain ⟨hd, hl, hu⟩ := roundUpMultiple_spec M.pos radius
  let b (p : Fin cover.count) (j : Fin 3) := (cover.box p).lower j + offset
  have hB (p : Fin cover.count) (j : Fin 3) (hj : j ≠ cover.normal p) :
      (cover.box p).lower j + radius ≤ b p j ∧
      b p j + radius < (cover.box p).upper j ∧ (M : ℤ) ∣ b p j - (cover.box p).lower j := by
    have hp := (cover.geometry p).transverseFat j hj
    change radius ≤ offset at hl
    change offset < radius + (M : ℤ) at hu
    dsimp only [b]
    rw [add_sub_cancel_left]
    exact ⟨by omega, by omega, hd⟩
  obtain ⟨D, hShape, hPiece, hPortSep, hLocalClear, hDis, hSub, hTile, hWalls⟩ :=
    joint I B E F movie start height width (2 * limit) space arrayBase hHeight
      hFSub hESub hSep hArray cover b S hB
  let slots := Σ p : ↥I, Fin (S p).count
  let κ := Fin cover.count ⊕ slots
  let normal (p : κ) := movie.succAbove (Sum.elim cover.normal (fun q : slots => (S q.1).normal q.2) p)
  have hSlots : Fintype.card slots ≤ 6 * countBound := by
    change Fintype.card (Σ p : ↥I, Fin (S p).count) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ p : ↥I, (6 : ℕ) := Finset.sum_le_sum (fun p _ => by rw [Fintype.card_fin]; exact (S p).count_le)
      _ = 6 * I.card := by simp [Nat.mul_comm]
      _ ≤ 6 * countBound := Nat.mul_le_mul_left _ hCount
  have hN : Fintype.card κ ≤ 2 * limit + 6 * countBound := by
    change Fintype.card (Fin cover.count ⊕ slots) ≤ _
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add cover.count_le hSlots
  obtain ⟨ports, hWidths, hPortClear, e, he⟩ :=
    exists_literalTopPorts_of_protectedBoxes M movie (start + (height : ℤ)) C (2 * limit + 6 * countBound) hC
      D normal guard hGuard hN (fun _ => Fin.succAbove_ne _ _)
      (fun p => (hShape p).2.2.1) (fun p => (hShape p).2.2.2.1)
      (fun p j hj => (hShape p).2.2.2.2.2 j hj) (fun p => (hShape p).2.2.2.2.1) hPortSep
  let primitive (p : κ) := Sum.elim cover.box (fun q : slots => (S q.1).box q.2) p
  let footprint (p : κ) := projectedLatticeBox (D p) movie
  have hDP (p : κ) (j : Fin 4) : (D p).lower j < (D p).upper j := by
    by_cases hj : j = normal p
    · subst j
      exact (hShape p).2.2.1
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le ((hShape p).2.2.2.2.2 j hj).1)
  have hFP (p : κ) (j : Fin 3) : (footprint p).lower j < (footprint p).upper j :=
    hDP p (movie.succAbove j)
  have hFootSub (p : κ) : (footprint p).finsetCells ⊆ (primitive p).finsetCells :=
    projectedLatticeBox_cells_subset_of_extruded movie start height _ (hDP p movie) (hPiece p)
  have hCoverSub (p : Fin cover.count) : (cover.box p).finsetCells ⊆ core := by
    calc
      _ ⊆ Finset.univ.biUnion (fun q => (cover.box q).finsetCells) :=
        Finset.subset_biUnion_of_mem _ (Finset.mem_univ p)
      _ = core \ arrayBase := cover.cover
      _ ⊆ core := Finset.sdiff_subset
  have hCollarSub (p : slots) : ((S p.1).box p.2).finsetCells ⊆ (E p.1.val).finsetCells := by
    refine Finset.Subset.trans ?_ (Finset.sdiff_subset :
      (E p.1.val).finsetCells \ (F p.1.val).finsetCells ⊆ (E p.1.val).finsetCells)
    rw [← (S p.1).cover]
    exact (Finset.subset_biUnion_of_mem (fun q => ((S p.1).box q).finsetCells)
      (Finset.mem_univ p.2)).trans Finset.subset_union_left
  have hSafe (p : κ) (q : ι) (hq : q ∈ I) : (footprint p).SeparatedBy (F q) space := by
    have outside (hBase : (footprint p).finsetCells ⊆ B.finsetCells)
        (hDis : Disjoint (footprint p).finsetCells (E q).finsetCells) :
        (footprint p).SeparatedBy (F q) space := by
      apply hOutside q hq _ (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hFP p) hBase) (hFP p)
      apply HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hFP p)
      · exact fun j => sub_pos.mp ((Int.ofNat_lt.mpr hPad).trans_le (hEW q hq j))
      · apply Set.disjoint_left.mpr
        intro u hu hv
        exact Finset.disjoint_left.mp hDis (((footprint p).mem_finsetCells_iff u).mpr hu)
          (((E q).mem_finsetCells_iff u).mpr hv)
    cases p with
    | inl p =>
      have hU := (hFootSub (.inl p)).trans (hCoverSub p)
      apply outside (hU.trans Finset.sdiff_subset)
      have hd : Disjoint core (I.biUnion fun t => (E t).finsetCells) := Finset.sdiff_disjoint
      exact hd.mono hU (Finset.subset_biUnion_of_mem (fun t => (E t).finsetCells) hq)
    | inr p =>
      by_cases h : p.1.val = q
      · subst q
        exact hLocalClear p
      · have hU := (hFootSub (.inr p)).trans (hCollarSub p)
        exact outside (hU.trans (hESub p.1.val p.1.property)) ((hSep p.1.property hq h).mono_left hU)
  have hSafePort (p : Fin ports.count) (q : ι) (hq : q ∈ I) : (ports.footprint p).SeparatedBy (F q) space := by
    change (projectedLatticeBox (ports.box p) movie).SeparatedBy (F q) space
    rw [(he p).1]
    exact hSafe (e p) q hq
  have hEmptyCollar (p : κ) (q : ↥I) (hEmpty : (S q).count = 0) :
      (footprint p).SeparatedBy (E q.val) 0 := by
    apply HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hFP p)
      (fun j => sub_pos.mp ((Int.ofNat_lt.mpr hPad).trans_le (hEW q.val q.property j)))
    have hd : Disjoint (footprint p).finsetCells (E q.val).finsetCells := by
      cases p with
      | inl p =>
          have hU := (hFootSub (.inl p)).trans (hCoverSub p)
          have hD : Disjoint core (I.biUnion fun t => (E t).finsetCells) := Finset.sdiff_disjoint
          exact hD.mono hU (Finset.subset_biUnion_of_mem (fun t => (E t).finsetCells) q.property)
      | inr p =>
          by_cases heq : p.1.val = q.val
          · have he' : p.1 = q := Subtype.ext heq
            have hz : (S p.1).count = 0 := he'.symm ▸ hEmpty
            have hh := p.2.isLt
            omega
          · exact (hSep p.1.property q.property heq).mono_left ((hFootSub (.inr p)).trans (hCollarSub p))
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp hd (((footprint p).mem_finsetCells_iff u).mpr hu)
      (((E q.val).mem_finsetCells_iff u).mpr hv)
  have hEmptyPort (p : Fin ports.count) (q : ↥I) (hEmpty : (S q).count = 0) :
      (ports.footprint p).SeparatedBy (E q.val) 0 := by
    change (projectedLatticeBox (ports.box p) movie).SeparatedBy (E q.val) 0
    rw [(he p).1]
    exact hEmptyCollar (e p) q hEmpty
  have hMarginAt (p : κ) (j : Fin 3) (hj : movie.succAbove j = normal p) :
      ((footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (footprint p).lower j - B.lower j) ∧
      ((footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (footprint p).upper j) := by
    let n (q : κ) := Sum.elim cover.normal (fun q : slots => (S q.1).normal q.2) q
    have he : j = n p := Fin.succAbove_right_injective hj
    have hlo : (footprint p).lower j = (primitive p).lower j := by
      change (D p).lower (movie.succAbove j) = (primitive p).lower j
      rw [hj, (hShape p).1, he]
    have hup : (footprint p).upper j = (primitive p).upper j := by
      change (D p).upper (movie.succAbove j) = (primitive p).upper j
      rw [hj, (hShape p).2.1, he]
    rw [hlo, hup]
    cases p with
    | inl p =>
      have he' : j = cover.normal p := he
      subst j
      exact hSourceWall p
    | inr p =>
      have he' : j = (S p.1).normal p.2 := he
      subst j
      have hFirst := (hSMargin p.1 p.2).2.1
      have hLast := (hSMargin p.1 p.2).2.2
      simp only [primitive, n, Sum.elim_inr]
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  have hMargin (p : Fin ports.count) (j : Fin 3) (hj : movie.succAbove j = ports.normal p) :
      ((ports.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j) ∧
      ((ports.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j) := by
    have hFoot : ports.footprint p = footprint (e p) := by
      change projectedLatticeBox (ports.box p) movie = projectedLatticeBox (D (e p)) movie
      rw [(he p).1]
    rw [hFoot]
    exact hMarginAt (e p) j (hj.trans (he p).2)
  have hHostIn (p : κ) : (primitive p).finsetCells ⊆ B.finsetCells := by
    cases p with
    | inl p => exact (hCoverSub p).trans Finset.sdiff_subset
    | inr p => exact (hCollarSub p).trans (hESub p.1.val p.1.property)
  let n (p : κ) : Fin 3 := Sum.elim cover.normal (fun q : slots => (S q.1).normal q.2) p
  have hHost (p : κ) : (primitive p).IsNestedIn B := by
    apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset _ (hHostIn p)
    intro j
    by_cases hj : j = n p
    · subst j
      have hp := (hShape p).2.2.1
      exact (hShape p).1 ▸ (hShape p).2.1 ▸ hp
    · have hw := hWalls p j hj
      change (primitive p).lower j + guard ≤ (footprint p).lower j ∧
        (footprint p).upper j + guard ≤ (primitive p).upper j at hw
      have hf := hFP p j
      omega
  have hTransverse (p : Fin ports.count) (j : Fin 3) (hj : movie.succAbove j ≠ ports.normal p) :
      B.lower j + guard ≤ (ports.footprint p).lower j ∧
      (ports.footprint p).upper j + guard ≤ B.upper j := by
    have hne : j ≠ n (e p) := fun h => hj ((congrArg movie.succAbove h).trans (he p).2.symm)
    have hw := hWalls (e p) j hne
    have hB := hHost (e p) j
    have hFoot : ports.footprint p = footprint (e p) := by
      change projectedLatticeBox (ports.box p) movie = projectedLatticeBox (D (e p)) movie
      rw [(he p).1]
    rw [hFoot]
    change (primitive (e p)).lower j + guard ≤ (footprint (e p)).lower j ∧
      (footprint (e p)).upper j + guard ≤ (primitive (e p)).upper j at hw
    exact ⟨by omega, by omega⟩
  have hNormalAt (p : κ) (j : Fin 3) (hj : movie.succAbove j = normal p) :
      (pad : ℤ) ≤ (footprint p).upper j - (footprint p).lower j ∧
      ((pad : ℤ) ≤ (footprint p).lower j - B.lower j ∨
        (pad : ℤ) ≤ B.upper j - (footprint p).upper j) := by
    have he : j = n p := Fin.succAbove_right_injective hj
    have hlo : (footprint p).lower j = (primitive p).lower j := by
      change (D p).lower (movie.succAbove j) = (primitive p).lower j
      rw [hj, (hShape p).1, he]
    have hup : (footprint p).upper j = (primitive p).upper j := by
      change (D p).upper (movie.succAbove j) = (primitive p).upper j
      rw [hj, (hShape p).2.1, he]
    rw [hlo, hup]
    cases p with
    | inl p =>
        have he' : j = cover.normal p := he
        subst j
        exact ⟨hSourceWidth p, hSourceFar p⟩
    | inr p =>
        have he' : j = (S p.1).normal p.2 := he
        subst j
        have hh := hSMargin p.1 p.2
        simp only [primitive, n, Sum.elim_inr]
        exact ⟨hh.1, Or.inl (by have h := hh.2.1; omega)⟩
  have hNormal (p : Fin ports.count) (j : Fin 3) (hj : movie.succAbove j = ports.normal p) :
      (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
      ((pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j ∨
        (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j) := by
    have hFoot : ports.footprint p = footprint (e p) := by
      change projectedLatticeBox (ports.box p) movie = projectedLatticeBox (D (e p)) movie
      rw [(he p).1]
    rw [hFoot]
    exact hNormalAt (e p) j (hj.trans (he p).2)
  exact ⟨k, hk, a, _, ports, hType, hGap, hApart, hArray, hWidths, hPortClear, hSafePort, hEmptyPort, hMargin,
    hDis, hSub, hTile, hTransverse, hNormal⟩

end ContinuousRectangleTilings

