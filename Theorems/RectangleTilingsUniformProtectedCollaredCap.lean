import Theorems.RectangleTilingsJointCollaredCap
import Theorems.RectangleTilingsIndexedMoviePorts
import Theorems.RectangleTilingsConstructedCollaredCap
import Theorems.RectangleTilingsCapCollarNormalMargins

/-! Uniform guarded cap construction using actual physical footprints. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar

def UniformProtectedCollaredCapAtScale (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (guard : ℤ) (pad C minimum capHeight scale : ℕ) : Prop :=
  ∀ space countBound oldBound arrayGap : ℕ, ∃ clearance room slotWidth arrayBound portBound : ℕ,
    ∀ {ι : Type} (B cell : HalfOpenLatticeBox 3) (I : Finset ι) (F : ι → HalfOpenLatticeBox 3),
    cell.IsNestedIn B → (∀ j, (slotWidth : ℤ) ≤ cell.upper j - cell.lower j) →
    I.card ≤ countBound → (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p ∈ I, (F p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (F p).upper j - (F p).lower j ∧
      (F p).upper j - (F p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j,
      ((F p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (F p).lower j - B.lower j) ∧
      ((F p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (F p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (clearance : ℤ)) →
    let V := B.finsetCells \ I.biUnion (fun p => (F p).finsetCells)
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V = 0 →
    ∀ (start : ℤ) (height : ℕ), capHeight ≤ height →
    ∃ k ≤ arrayBound, ∃ a : Fin k → Atom P,
    ∃ channels : Finset (Site 4),
    ∃ ports : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) portBound true channels,
      let A (p : Fin k) := arrayFootprint movie (a p) scale
      let occupied := extrudedRegion movie start height (Finset.univ.biUnion fun p => (A p).finsetCells)
      let full := extrudedRegion movie start height V
      (∀ p, (a p).height = height) ∧ Pairwise (fun p q => (A p).SeparatedBy (A q) (arrayGap : ℤ)) ∧
      (∀ p j, cell.lower j + (arrayGap : ℤ) ≤ (A p).lower j ∧
        (A p).upper j + (arrayGap : ℤ) ≤ cell.upper j) ∧
      (∀ p j, B.lower j + (arrayGap : ℤ) ≤ (A p).lower j ∧
        (A p).upper j + (arrayGap : ℤ) ≤ B.upper j) ∧
      (∀ p q, q ∈ I → (A p).SeparatedBy (F q) (arrayGap : ℤ)) ∧
      (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
      Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
      (∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (F q) (space : ℤ)) ∧
      (∀ p j, movie.succAbove j = ports.normal p →
        ((ports.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j) ∧
        ((ports.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j)) ∧
      Disjoint occupied channels ∧ occupied ∪ channels ⊆ full ∧
      FiniteRegionTiling P (full \ (occupied ∪ channels))

theorem TwoAxisCondition.exists_uniformProtectedCollaredCapAtScale_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4)
    (floor pad : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ C minimum capHeight minScale : ℕ, 0 < C ∧ floor ≤ C ∧ 0 < minimum ∧ 0 < capHeight ∧
      ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
        UniformProtectedCollaredCapAtScale P M movie guard pad C minimum capHeight scale := by
  classical
  obtain ⟨C, need, radius, hC, hFloor, hRadius, joint⟩ := hP.exists_jointCollaredCapExports_four M hM floor guard hGuard
  obtain ⟨cutoff, collar⟩ := hP.exists_capCollarPrimitives_four M hM radius hRadius.le
  let width := max pad ((2 * radius + (M : ℤ)).toNat + 1)
  have hWWidth : 2 * radius + (M : ℤ) < (width : ℤ) := by
    have h : (0 : ℤ) ≤ 2 * radius + (M : ℤ) := by positivity
    apply lt_of_lt_of_le _ (Int.ofNat_le.mpr (le_max_right _ _))
    rw [Nat.cast_add, Int.toNat_of_nonneg h]
    omega
  obtain ⟨baseMin, hBaseMin, core⟩ := exists_rawOuterCapPrimitives_in_cell_four M hM movie width
  let minimum := max baseMin (max cutoff width)
  let capHeight := max 1 (max need cutoff)
  let minScale := max baseMin width
  refine ⟨C, minimum, capHeight, minScale, hC, hFloor,
    hBaseMin.trans_le (le_max_left _ _), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro scale hScale hPhase space countBound oldBound arrayGap
  let W := (space + width + cutoff + 1) * (M : ℕ)
  have hW0 : space + width + cutoff + 1 ≤ W := by
    have hOne : 1 ≤ (M : ℕ) := M.pos
    simpa only [W, mul_one] using Nat.mul_le_mul_left (space + width + cutoff + 1) hOne
  have hW : 0 < W := by omega
  have hWPeriod : (M : ℕ) ∣ W := dvd_mul_left _ _
  obtain ⟨margin, wCore, slotWidth, arrayBound, coreBound, hArrayMargin, place⟩ :=
    core scale ((le_max_left _ _).trans hScale) hPhase countBound (oldBound + 2 * W) arrayGap
  let spacing := max margin space
  let clearance := 2 * W + spacing
  let room := wCore + oldBound + 1
  refine ⟨clearance, room, slotWidth, arrayBound, coreBound + 6 * countBound, ?_⟩
  intro ι B cell I F hCell hCellWidth hCount hWide hNested hWidths hBoundary hSep V hCharge start height hHeight
  let E (p : ι) := ambientColumnCollar B (F p) W

  have hMargin : W ≤ clearance := by dsimp only [clearance]; omega
  have hSpaceMargin : (margin : ℤ) ≤ (spacing : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hSpaceS : (space : ℤ) ≤ (spacing : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
  have hSpare : oldBound + 1 ≤ room := by dsimp only [room]; omega
  have hSpec (p : ι) (hp : p ∈ I) := ambientColumnCollar_spec B (F p) W hW (hNested p hp)
    (fun j => by have hh := hWidths p hp j; have hh' := hWide j; omega)
    (fun j => ⟨((hBoundary p hp j).1).imp id (fun h => (Int.ofNat_le.mpr hMargin).trans h),
      ((hBoundary p hp j).2).imp id (fun h => (Int.ofNat_le.mpr hMargin).trans h)⟩)
  have hGrowth (p : ι) (hp : p ∈ I) (j : Fin 3) :
      0 ≤ (F p).lower j - (E p).lower j ∧ (F p).lower j - (E p).lower j ≤ (W : ℤ) ∧
      0 ≤ (E p).upper j - (F p).upper j ∧ (E p).upper j - (F p).upper j ≤ (W : ℤ) :=
    (hSpec p hp).2.2.1 j
  have hEWidth (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (baseMin : ℤ) ≤ (E p).upper j - (E p).lower j ∧
      (E p).upper j - (E p).lower j ≤ ((oldBound + 2 * W : ℕ) : ℤ) := by
    obtain ⟨hl, hl', hu, hu'⟩ := hGrowth p hp j
    have h₁ := (Int.ofNat_le.mpr (show baseMin ≤ minimum from le_max_left _ _)).trans (hWidths p hp j).1
    have h₂ := (hWidths p hp j).2
    push_cast
    constructor <;> omega
  have hWGap (p : ι) (hp : p ∈ I) (j : Fin 3) :
      ((E p).lower j = B.lower j ∨ (margin : ℤ) ≤ (E p).lower j - B.lower j) ∧
      ((E p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (E p).upper j) := by
    obtain ⟨hl, hl', hu, hu'⟩ := hGrowth p hp j
    have hD : (clearance : ℤ) = 2 * (W : ℤ) + (spacing : ℤ) := by simp [clearance]
    constructor
    · rcases (hBoundary p hp j).1 with hh | hh
      · exact Or.inl (by simp [E, ambientColumnCollar, hh])
      · exact Or.inr (by omega)
    · rcases (hBoundary p hp j).2 with hh | hh
      · exact Or.inl (by simp [E, ambientColumnCollar, hh])
      · exact Or.inr (by omega)
  have hENested (p : ι) (hp : p ∈ I) : (E p).IsNestedIn B := (hSpec p hp).2.1
  have hESep : (I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (spacing : ℤ) := by
    intro p hp q hq hn
    obtain ⟨j, hj⟩ := hSep hp hq hn
    obtain ⟨_, hLp, _, hUp⟩ := hGrowth p hp j
    obtain ⟨_, hLq, _, hUq⟩ := hGrowth q hq j
    have hD : (clearance : ℤ) = 2 * (W : ℤ) + (spacing : ℤ) := by simp [clearance]
    refine ⟨j, ?_⟩
    exact hj.imp (fun h => by omega) (fun h => by omega)
  have hWidthMin : (width : ℤ) ≤ (minimum : ℤ) := by
    exact_mod_cast (show width ≤ minimum from (le_max_right cutoff width).trans (le_max_right _ _))
  have hCutMin : (cutoff : ℤ) ≤ (minimum : ℤ) := by
    exact_mod_cast (show cutoff ≤ minimum from (le_max_left cutoff width).trans (le_max_right _ _))
  have hHeightNeed : need ≤ height := ((le_max_left need cutoff).trans (le_max_right 1 _)).trans hHeight
  have hHeightCut : cutoff ≤ height := ((le_max_right need cutoff).trans (le_max_right 1 _)).trans hHeight
  have hW' : ((space + width + cutoff + 1 : ℕ) : ℤ) ≤ (W : ℤ) := Int.ofNat_le.mpr hW0
  push_cast at hW'
  have hL (p : ↥I) : Nonempty (CapCollarPrimitives P M movie start height radius (space : ℤ)
      (E p.val) (F p.val)) := by
    have hs := hSpec p.val p.property
    exact collar (E p.val) (F p.val) W space movie start height hs.1
      (fun j => hCutMin.trans (hWidths p.val p.property j).1)
      (fun j => hWWidth.trans_le (hWidthMin.trans (hWidths p.val p.property j).1))
      hs.2.2.2.1 hs.2.2.2.2 (Int.natCast_nonneg _) (by omega) (by omega)
      (Int.natCast_dvd_natCast.mpr hWPeriod) hHeightCut
  let S (p : ↥I) := Classical.choice (hL p)
  have hInside (p : ι) (hp : p ∈ I) : (F p).finsetCells ⊆ (E p).finsetCells :=
    (hSpec p hp).1.finsetCells_subset
  have hBase (p : ι) (hp : p ∈ I) : (E p).finsetCells ⊆ B.finsetCells :=
    (hENested p hp).finsetCells_subset
  have hED : (I : Set ι).PairwiseDisjoint (fun p => (E p).finsetCells) :=
    fun _ hp _ hq hn => (hESep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  let palette := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hPer (R : Box 3) (hR : R ∈ palette) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  let U := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
  have hNeutral : finiteRegionCharge palette U = 0 :=
    cap_core_projected_zero_of_neutral_collars (hP.deleteAxisPalette movie) M hPer I B.finsetCells
      (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) hInside hBase hED
      (fun p hp => (S ⟨p, hp⟩).charge) hCharge
  have hLarge (j : Fin 3) : (wCore : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (show wCore ≤ room from by dsimp only [room]; omega)).trans (hWide j)
  obtain ⟨k, hk, a, hType, hCellClear, hClear, hAsep, hAfree, hAT, cover, hCoverWide⟩ :=
    place B cell I E hCell hCellWidth hCount hLarge hENested hEWidth hWGap
      (fun _ hp _ hq hn => (hESep hp hq hn).lower_gap hSpaceMargin) hNeutral height
  let A (p : Fin k) := arrayFootprint movie (a p) scale
  let T := Finset.univ.biUnion fun p => (A p).finsetCells
  let offset := roundUpMultiple (M : ℕ) radius
  obtain ⟨hd, hl, hh⟩ := roundUpMultiple_spec M.pos radius
  have hd' : (M : ℤ) ∣ offset := hd
  have hl' : radius ≤ offset := hl
  have hh' : offset < radius + (M : ℤ) := hh
  let b (p : Fin cover.count) (j : Fin 3) := (cover.box p).lower j + offset
  have hB (p : Fin cover.count) (j : Fin 3) (_ : j ≠ cover.normal p) :
      (cover.box p).lower j + radius ≤ b p j ∧ b p j + radius < (cover.box p).upper j ∧
        (M : ℤ) ∣ b p j - (cover.box p).lower j := by
    have h := hCoverWide p j
    dsimp only [b]
    rw [add_sub_cancel_left]
    exact ⟨by omega, by omega, hd'⟩
  obtain ⟨D, hShape, hPortPiece, hSepD, hLocalClear, hAd, hSub, hTile, _⟩ := joint I B E F movie start height width coreBound
    space T hHeightNeed hInside hBase hED hAT cover b S hB
  let slots := Σ p : ↥I, Fin (S p).count
  let keys := Fin cover.count ⊕ slots
  let normal (p : keys) := movie.succAbove (Sum.elim cover.normal (fun r => (S r.1).normal r.2) p)
  let channels := (Finset.univ : Finset keys).biUnion fun p => (D p).finsetCells
  have hSlotCount : Fintype.card slots ≤ 6 * countBound := by
    change Fintype.card (Σ p : ↥I, Fin (S p).count) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : ↥I, (6 : ℕ) := Finset.sum_le_sum (fun p _ => by rw [Fintype.card_fin]; exact (S p).count_le)
      _ = 6 * I.card := by simp [Nat.mul_comm]
      _ ≤ 6 * countBound := Nat.mul_le_mul_left _ hCount
  have hTotalCount : Fintype.card keys ≤ coreBound + 6 * countBound := by
    change Fintype.card (Fin cover.count ⊕ slots) ≤ _
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add cover.count_le hSlotCount
  have hDis (p q : keys) (hne : p ≠ q) : Disjoint (D p).finsetCells (D q).finsetCells := by
    have hBaseDis := (hSepD hne).disjoint_finsetCells hGuard
    apply Finset.disjoint_left.mpr
    intro u hp hq
    have hP : movie.removeNth u ∈ (projectedLatticeBox (D p) movie).finsetCells :=
      ((projectedLatticeBox (D p) movie).mem_finsetCells_iff _).mpr
        (fun j => ((D p).mem_finsetCells_iff u).mp hp (movie.succAbove j))
    have hQ : movie.removeNth u ∈ (projectedLatticeBox (D q) movie).finsetCells :=
      ((projectedLatticeBox (D q) movie).mem_finsetCells_iff _).mpr
        (fun j => ((D q).mem_finsetCells_iff u).mp hq (movie.succAbove j))
    exact Finset.disjoint_left.mp hBaseDis hP hQ
  obtain ⟨ports, ident, hIdent⟩ :=
    exists_literalMoviePorts_of_indexed M movie (start + (height : ℤ)) (C + (M : ℕ))
      (coreBound + 6 * countBound) true D normal hTotalCount
      (fun _ => Fin.succAbove_ne _ _) (fun p => (hShape p).2.2.1) (fun p => (hShape p).2.2.2.1)
      (fun p j hj => by
        obtain ⟨hl, hu⟩ := (hShape p).2.2.2.2.2 j hj
        have h0 : (0 : ℤ) < C := by exact_mod_cast hC
        push_cast
        exact ⟨h0.trans_le hl, hu.le⟩)
      (fun p => (hShape p).2.2.2.2.1) hDis
  let primitive : keys → HalfOpenLatticeBox 3 := Sum.elim cover.box (fun r => (S r.1).box r.2)
  let footprint (p : keys) := projectedLatticeBox (D p) movie
  have hPortPos (p : keys) (j : Fin 4) : (D p).lower j < (D p).upper j := by
    by_cases he : j = normal p
    · subst j
      exact (hShape p).2.2.1
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le ((hShape p).2.2.2.2.2 j he).1)
  have hFootPos (p : keys) (j : Fin 3) : (footprint p).lower j < (footprint p).upper j :=
    hPortPos p (movie.succAbove j)
  have hFootSub (p : keys) : (footprint p).finsetCells ⊆ (primitive p).finsetCells :=
    projectedLatticeBox_cells_subset_of_extruded movie start height _ (hPortPos p movie) (hPortPiece p)
  have coreSub (p : Fin cover.count) : (cover.box p).finsetCells ⊆ U \ T := by
    calc
      _ ⊆ Finset.univ.biUnion (fun j => (cover.box j).finsetCells) :=
        Finset.subset_biUnion_of_mem _ (Finset.mem_univ p)
      _ = _ := cover.cover
  have collarSub (p : slots) : ((S p.1).box p.2).finsetCells ⊆ (E p.1.val).finsetCells := by
    have h : ((S p.1).box p.2).finsetCells ⊆
        (Finset.univ.biUnion fun j => ((S p.1).box j).finsetCells) ∪ (S p.1).direct :=
      (Finset.subset_biUnion_of_mem (fun j => ((S p.1).box j).finsetCells) (Finset.mem_univ p.2)).trans
        Finset.subset_union_left
    rw [(S p.1).cover] at h
    exact h.trans Finset.sdiff_subset
  have hPhysicalClear (p : keys) (q : ι) (hq : q ∈ I) :
      (footprint p).SeparatedBy (F q) (space : ℤ) := by
    cases p with
    | inl p =>
      have hU := (hFootSub (.inl p)).trans ((coreSub p).trans Finset.sdiff_subset)
      have hNorth : (footprint (.inl p)).IsNestedIn B :=
        HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hFootPos (.inl p)) (hU.trans Finset.sdiff_subset)
      have hApart : Disjoint (footprint (.inl p)).cells (E q).cells := by
        apply Set.disjoint_left.mpr
        intro v hv he
        have hh := Finset.mem_sdiff.mp (hU (((footprint (.inl p)).mem_finsetCells_iff v).mpr hv))
        exact hh.2 (Finset.mem_biUnion.mpr ⟨q, hq, ((E q).mem_finsetCells_iff v).mpr he⟩)
      have hFPos (j : Fin 3) : (F q).lower j < (F q).upper j :=
        sub_pos.mp ((Int.ofNat_lt.mpr (hBaseMin.trans_le (le_max_left _ _))).trans_le (hWidths q hq j).1)
      exact (outsideColumnCollar_box_separated hNorth (hFootPos (.inl p)) hFPos hApart).lower_gap (by omega)
    | inr p =>
      by_cases he : p.1.val = q
      · subst q
        exact hLocalClear p
      · have hn : (footprint (.inr p)).IsNestedIn (E p.1.val) :=
          HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hFootPos (.inr p))
            ((hFootSub (.inr p)).trans (collarSub p))
        obtain ⟨j, hs⟩ := ((hESep p.1.property hq he).lower_gap hSpaceS).subbox_left hn
        obtain ⟨hl, _, hu⟩ := (hSpec q hq).1 j
        change (E q).lower j ≤ (F q).lower j at hl
        change (F q).upper j ≤ (E q).upper j at hu
        exact ⟨j, hs.imp (fun h => by omega) (fun h => by omega)⟩
  let old := I.disjSum (Finset.univ : Finset (Fin k))
  let oldBox : ι ⊕ Fin k → HalfOpenLatticeBox 3 := Sum.elim E A
  let occupiedBase := I.biUnion fun p => (E p).finsetCells
  have hOldCells : old.biUnion (fun p => (oldBox p).finsetCells) = occupiedBase ∪ T := by
    ext u
    simp only [old, occupiedBase, T, Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, rfl⟩), h⟩
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, h⟩
    · rintro (⟨q, hq, h⟩ | ⟨q, h⟩)
      · exact ⟨.inl q, Or.inl ⟨q, hq, rfl⟩, h⟩
      · exact ⟨.inr q, Or.inr ⟨q, rfl⟩, h⟩
  have hPart : U \ T = B.finsetCells \ old.biUnion (fun p => (oldBox p).finsetCells) := by
    rw [hOldCells]
    ext u
    simp only [U, occupiedBase, Finset.mem_sdiff, Finset.mem_union]
    tauto
  let fullCover := cover.castRegion hPart
  have hOldNest (p : ι ⊕ Fin k) (hp : p ∈ old) : (oldBox p).IsNestedIn B := by
    cases p with
    | inl p => exact hENested p (Finset.inl_mem_disjSum.mp hp)
    | inr p =>
      intro j
      obtain ⟨hl, hu⟩ := hClear p j
      change B.lower j + (margin : ℤ) ≤ (A p).lower j at hl
      change (A p).upper j + (margin : ℤ) ≤ B.upper j at hu
      change B.lower j ≤ (A p).lower j ∧ (A p).lower j ≤ (A p).upper j ∧ (A p).upper j ≤ B.upper j
      exact ⟨by omega, arrayFootprint_ordered movie (a p) scale j, by omega⟩
  have hOldWidth (p : ι ⊕ Fin k) (hp : p ∈ old) (j : Fin 3) :
      (width : ℤ) ≤ (oldBox p).upper j - (oldBox p).lower j := by
    cases p with
    | inl p =>
      have h := hWidths p (Finset.inl_mem_disjSum.mp hp) j
      obtain ⟨hl, _, hu⟩ := (hSpec p (Finset.inl_mem_disjSum.mp hp)).1 j
      change (E p).lower j ≤ (F p).lower j at hl
      change (F p).upper j ≤ (E p).upper j at hu
      change (width : ℤ) ≤ (E p).upper j - (E p).lower j
      omega
    | inr p =>
      change (width : ℤ) ≤ (arrayFootprint movie (a p) scale).upper j -
        (arrayFootprint movie (a p) scale).lower j
      rw [arrayFootprint_width]
      have hSmall : width ≤ scale := (le_max_right baseMin width).trans hScale
      have hSide := (deleteAxisBox movie (a p).tile.val j).pos
      exact Int.ofNat_le.mpr (hSmall.trans (by simpa using Nat.mul_le_mul_left scale hSide))
  have hOldDis : (old : Set (ι ⊕ Fin k)).PairwiseDisjoint (fun p => (oldBox p).finsetCells) := by
    intro p hp q hq hne
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        exact hED (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
          (fun he => hne (congrArg Sum.inl he))
      | inr q => exact ((hAfree q p (Finset.inl_mem_disjSum.mp hp)).disjoint_finsetCells
          (Int.natCast_nonneg _)).symm
    | inr p =>
      cases q with
      | inl q => exact (hAfree p q (Finset.inl_mem_disjSum.mp hq)).disjoint_finsetCells (Int.natCast_nonneg _)
      | inr q => exact (hAsep (fun he => hne (congrArg Sum.inr he))).disjoint_finsetCells (Int.natCast_nonneg _)
  have hpWidth : (pad : ℤ) ≤ (width : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hWidthPos : (0 : ℤ) < (width : ℤ) := by omega
  have hBdry (p : keys) (j : Fin 3) (hj : movie.succAbove j = normal p) :
      ((footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (footprint p).lower j - B.lower j) ∧
      ((footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (footprint p).upper j) := by
    have hAxis : j = Sum.elim cover.normal (fun r : slots => (S r.1).normal r.2) p :=
      Fin.succAbove_right_injective hj
    have hl : (footprint p).lower j = (primitive p).lower j := by
      change (D p).lower (movie.succAbove j) = (primitive p).lower j
      rw [hj, (hShape p).1, hAxis]
    have hu : (footprint p).upper j = (primitive p).upper j := by
      change (D p).upper (movie.succAbove j) = (primitive p).upper j
      rw [hj, (hShape p).2.1, hAxis]
    rw [hl, hu]
    cases p with
    | inl p =>
      have hb := fullCover.boundaryGaps_of_fatComplement B old oldBox M width coreBound (width : ℤ) hWidthPos
        hOldNest hOldWidth hOldDis hCoverWide p j
      exact ⟨hb.1.imp_right (fun he => hpWidth.trans he), hb.2.imp_right (fun he => hpWidth.trans he)⟩
    | inr p =>
      let f := S p.1
      have he : j = f.normal p.2 := hAxis
      have hGap (j : Fin 3) :
          ((F p.1.val).lower j = B.lower j ∨ (W : ℤ) + (pad : ℤ) ≤ (F p.1.val).lower j - B.lower j) ∧
          ((F p.1.val).upper j = B.upper j ∨ (W : ℤ) + (pad : ℤ) ≤ B.upper j - (F p.1.val).upper j) := by
        have hb := hBoundary p.1.val p.1.property j
        have hs : (W : ℤ) + (pad : ℤ) ≤ (clearance : ℤ) := by
          simp only [clearance, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          omega
        exact ⟨hb.1.imp_right (fun h => hs.trans h), hb.2.imp_right (fun h => hs.trans h)⟩
      have h := annularGridInterval_normal_margin W (f.normal p.2) (f.side p.2) (pad : ℤ)
        (hNested p.1.val p.1.property)
        (fun j => hpWidth.trans (hWidthMin.trans (hWidths p.1.val p.1.property j).1))
        hGap (f.side_available p.2)
      let interval := annularGridInterval (E p.1.val) (F p.1.val) (f.normal p.2) (some (f.side p.2))
      change B.lower (f.normal p.2) + (pad : ℤ) ≤ interval.1 ∧
        interval.2 + (pad : ℤ) ≤ B.upper (f.normal p.2) at h
      have hb := f.normal_bounds p.2
      change (f.box p.2).lower (f.normal p.2) = interval.1 ∧
        (f.box p.2).upper (f.normal p.2) = interval.2 at hb
      rw [← hb.1, ← hb.2] at h
      subst j
      change B.lower (f.normal p.2) + (pad : ℤ) ≤ (f.box p.2).lower (f.normal p.2) ∧
        (f.box p.2).upper (f.normal p.2) + (pad : ℤ) ≤ B.upper (f.normal p.2) at h
      change ((f.box p.2).lower (f.normal p.2) = B.lower (f.normal p.2) ∨ _) ∧
        ((f.box p.2).upper (f.normal p.2) = B.upper (f.normal p.2) ∨ _)
      exact ⟨Or.inr (le_sub_iff_add_le.mpr (by simpa only [add_comm] using h.1)),
        Or.inr (le_sub_iff_add_le.mpr (by simpa only [add_comm] using h.2))⟩
  have hGap : (arrayGap : ℤ) ≤ margin := Int.ofNat_le.mpr hArrayMargin
  refine ⟨k, hk, a, channels, ports, hType, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hAd, hSub, hTile⟩
  · intro p q hpq
    exact (hAsep hpq).lower_gap hGap
  · intro p j
    obtain ⟨hl, hu⟩ := hCellClear p j
    exact ⟨by omega, by omega⟩
  · intro p j
    obtain ⟨hl, hu⟩ := hClear p j
    exact ⟨by omega, by omega⟩
  · intro p q hq
    obtain ⟨j, hj⟩ := (hAfree p q hq).lower_gap hGap
    obtain ⟨hlo, _, hhi⟩ := (hSpec q hq).1 j
    change (E q).lower j ≤ (F q).lower j at hlo
    change (F q).upper j ≤ (E q).upper j at hhi
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  · intro p j hj
    rw [(hIdent p).1]
    exact ((hShape (ident p)).2.2.2.2.2 j (by simpa only [(hIdent p).2] using hj)).1
  · intro p q hne
    change (projectedLatticeBox (ports.box p) movie).SeparatedBy (projectedLatticeBox (ports.box q) movie) guard
    rw [(hIdent p).1, (hIdent q).1]
    exact hSepD (fun h => hne (ident.injective h))

  · intro p q hq
    change (projectedLatticeBox (ports.box p) movie).SeparatedBy (F q) (space : ℤ)
    rw [(hIdent p).1]
    exact hPhysicalClear (ident p) q hq
  · intro p j hj
    have hNorm := (hIdent p).2
    have hj' : movie.succAbove j = normal (ident p) := hj.trans hNorm
    change ((projectedLatticeBox (ports.box p) movie).lower j = B.lower j ∨
      (pad : ℤ) ≤ (projectedLatticeBox (ports.box p) movie).lower j - B.lower j) ∧
      ((projectedLatticeBox (ports.box p) movie).upper j = B.upper j ∨
      (pad : ℤ) ≤ B.upper j - (projectedLatticeBox (ports.box p) movie).upper j)
    rw [(hIdent p).1]
    exact hBdry (ident p) j hj'

end ContinuousRectangleTilings
