import Theorems.RectangleTilingsSharedCohortCapScale
import Theorems.RectangleTilingsArrayHeightGroups
import Theorems.RectangleTilingsArrayBoundaryJoins

/-! Positive replacements of physically placed rows at one literal height. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- The literal base footprints of one indexed array row. -/
def arrayRowBase {n : ℕ} (i : Fin 4) (scale : ℕ) (a : Fin n → Atom P) : Finset (Site 3) :=
  Finset.univ.biUnion fun j => (arrayFootprint i (a j) scale).finsetCells

/-- An indexing can retain multiplicities even when requested phases coincide. -/
def indexedArrayInventory {n : ℕ} (a : Fin n → Atom P) : Multiset (Atom P) :=
  (Finset.univ : Finset (Fin n)).val.map a

theorem exists_indexedArrayInventory_eq (row : Multiset (Atom P)) :
    ∃ a : Fin row.card → Atom P, indexedArrayInventory a = row := by
  induction row using Quotient.inductionOn with
  | h l =>
    change ∃ a : Fin l.length → Atom P, indexedArrayInventory a = (l : Multiset (Atom P))
    exact ⟨l.get, by rw [indexedArrayInventory, Fin.univ_val_map, List.ofFn_get]⟩

theorem footprintCharge_sum_eq_zero_of_neutral_row {n k : ℕ}
    (M : ℕ+) (i : Fin 4) (a : Fin n → Atom P) (hk : 0 < k)
    (hHeight : ∀ j, (a j).height = k) (hZero : inventoryCharge M i (indexedArrayInventory a) = 0) :
    ∑ j, footprintCharge M i (a j) = 0 := by
  have h := congrArg (fun p : Polynomial (Base M) => p.coeff 0) hZero
  change (inventoryCharge M i (indexedArrayInventory a)).coeff 0 = (0 : Polynomial (Base M)).coeff 0 at h
  rw [inventoryCharge_coeff, Polynomial.coeff_zero] at h
  simpa only [indexedArrayInventory, Multiset.map_map, Function.comp_def, hHeight,
    if_pos hk, Finset.sum] using h

theorem arrayRowBase_periodCharge_eq_zero {n k : ℕ} (M : ℕ+) (i : Fin 4)
    (scale : ℕ) (a : Fin n → Atom P) (hk : 0 < k)
    (hScale : Nat.ModEq (M : ℕ) scale 1) (hHeight : ∀ j, (a j).height = k)
    (hZero : inventoryCharge M i (indexedArrayInventory a) = 0)
    (hDisj : Pairwise fun j t => Disjoint (arrayFootprint i (a j) scale).finsetCells
      (arrayFootprint i (a t) scale).finsetCells) :
    finiteRegionCharge (periodPalette M) (arrayRowBase i scale a) = 0 := by
  calc
    _ = ∑ j, finiteRegionCharge (periodPalette M) (arrayFootprint i (a j) scale).finsetCells := by
      unfold arrayRowBase
      conv_lhs => unfold finiteRegionCharge
      rw [Finset.sum_biUnion (fun _ _ _ _ h => hDisj h)]
      rfl
    _ = 0 := by
      simp_rw [arrayFootprint_charge M i _ scale hScale]
      exact footprintCharge_sum_eq_zero_of_neutral_row M i a hk hHeight hZero

theorem row_literalPrefix_eq {n k : ℕ} (i : Fin 4) (scale : ℕ) (start : ℤ)
    (a : Fin n → Atom P) (hHeight : ∀ j, (a j).height = k) :
    literalPrefixRegion i start (start + (k : ℤ)) (arrayRowBase i scale a) =
      arrayInputPrefix Finset.univ i scale start a := by
  simp only [literalPrefixRegion, add_sub_cancel_left, Int.toNat_natCast,
    arrayRowBase, extrudedRegion_biUnion, arrayInputPrefix, hHeight]

theorem row_literalTail_eq {n k : ℕ} (i : Fin 4) (scale height : ℕ) (start : ℤ)
    (a : Fin n → Atom P) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ height) :
    literalTailRegion i (start + (k : ℤ)) (start + (height : ℤ)) (arrayRowBase i scale a) =
      arrayOutputTail Finset.univ i scale start height a := by
  simp only [literalTailRegion, add_sub_add_left_eq_sub, ← Nat.cast_sub hk,
    Int.toNat_natCast, arrayRowBase, extrudedRegion_biUnion, arrayOutputTail, hHeight]

/-- The room and the whole finite set of exported prisms are literal. The
auxiliary partition specifies the period-divisible base interval of each port. -/
structure GroupedArrayTopExports (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (upper bound : ℕ) (cut top : ℤ) (upperBase : Finset (Site 3)) where
  cover : AuxiliaryBasePrimitiveCover M upper bound upperBase
  box : Fin cover.count → HalfOpenLatticeBox 4
  support : ∀ t, let axis := i.succAbove (cover.normal t)
    (box t).lower axis = (cover.box t).lower (cover.normal t) ∧
    (box t).upper axis = (cover.box t).upper (cover.normal t) ∧
    (box t).upper i = top ∧
    ∀ j ≠ axis, 0 < (box t).upper j - (box t).lower j ∧
      (box t).upper j - (box t).lower j ≤ (upper : ℤ)
  disjoint : Pairwise fun t s => Disjoint (box t).finsetCells (box s).finsetCells
  contained : (Finset.univ.biUnion fun t => (box t).finsetCells) ⊆ literalTailRegion i cut top upperBase
  charge : finiteRegionCharge P (Finset.univ.biUnion fun t => (box t).finsetCells) =
    finiteRegionCharge P (literalTailRegion i cut top upperBase)

def GroupedArrayTopExports.region {M : ℕ+} {i : Fin 4} {upper bound : ℕ}
    {cut top : ℤ} {upperBase : Finset (Site 3)}
    (R : GroupedArrayTopExports P M i upper bound cut top upperBase) : Finset (Site 4) :=
  Finset.univ.biUnion fun t => (R.box t).finsetCells

/-- A neutral birth needs just one all-period room. Given only the requested
types, phases and literal height, place every array, tile the lower prism by
originals, and compile a uniformly bounded upper partition to final-face exits. -/
theorem exists_positiveNeutralArrayBirth_four (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (maxCount : ℕ) :
    ∃ lower upper minScale : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < minScale ∧
      ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∃ margin room bound : ℕ, 0 < margin ∧
      ∀ {n : ℕ}, n ≤ maxCount → ∀ (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3)
        (start : ℤ) (k height : ℕ),
        (∀ j, (a j).height = k) → inventoryCharge M i (indexedArrayInventory a) = 0 →
        lower ≤ k → k + upper ≤ height → (M : ℕ) ∣ height →
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
        ∃ placed : Fin n → Atom P,
          (∀ j, (placed j).tile = (a j).tile ∧ (placed j).height = (a j).height ∧
            ∀ t, Int.ModEq (M : ℤ) ((placed j).anchor t) ((a j).anchor t)) ∧
          (∀ j t, B.lower t + (margin : ℤ) ≤ (arrayFootprint i (placed j) scale).lower t ∧
            (arrayFootprint i (placed j) scale).upper t + (margin : ℤ) ≤ B.upper t) ∧
          Pairwise (fun j t => (arrayFootprint i (placed j) scale).SeparatedBy
            (arrayFootprint i (placed t) scale) (margin : ℤ)) ∧
          ∃ R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
            (B.finsetCells \ arrayRowBase i scale placed),
          FiniteRegionTiling P (extrudedRegion i start height B.finsetCells \
            (arrayOutputTail Finset.univ i scale start height placed ∪ R.region)) := by
  classical
  obtain ⟨lower, upper, hLower, hUpper, compile⟩ :=
    hP.exists_positiveLiteralCohortConverter_threshold_four M hM
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M upper
  obtain ⟨aMin, hMin, fill⟩ := exists_uniform_auxiliaryCap_primitiveCover M c d hcd upper hc hd
  refine ⟨lower, upper, aMin, hLower, hUpper, hMin, ?_⟩
  intro scale hScaleMin hScale
  obtain ⟨fat, margin, bound, _, hMargin, fill⟩ := fill 1 maxCount (scale * (M : ℕ))
  let room := max (max lower fat) (footprintPackingWidth M scale margin maxCount)
  refine ⟨margin, room, bound, hMargin, ?_⟩
  intro n hn a B start k height hHeight hNeutral hFront hRear hPeriod hRoom hDiv
  have hWidth (j : Fin 3) : (footprintPackingWidth M scale margin n : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr ((footprintPackingWidth_mono M scale margin hn).trans (le_max_right _ _))).trans (hRoom j)
  obtain ⟨placed, hPlaced, hInside, hSep, _, hRowCharge⟩ :=
    exists_positiveFootprintPlacement M i hM n scale margin hScale B a hWidth
  let A := arrayRowBase i scale placed
  have hRowHeight (j : Fin n) : (placed j).height = k := (hPlaced j).2.1.trans (hHeight j)
  have hA : A ⊆ B.finsetCells := by
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    apply (B.mem_finsetCells_iff u).mpr
    intro t
    have hw := ((arrayFootprint i (placed j) scale).mem_finsetCells_iff u).mp hj t
    have hI := hInside j t
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    omega
  have hCoreLower (j : Fin 3) : (lower : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr ((le_max_left lower fat).trans (le_max_left _ _))).trans (hRoom j)
  have hOrdered (j : Fin 3) : B.lower j ≤ B.upper j := by have h := hCoreLower j; omega
  let core : CohortCoreCover M lower B.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => B) (fun _ => hCoreLower)
      (fun _ => ⟨0, fun j _ => hDiv j⟩) (fun t s h => (h (Subsingleton.elim t s)).elim) (by simp)
  have hAZero : finiteRegionCharge (periodPalette M) A = 0 :=
    hRowCharge.trans (footprintCharge_sum_eq_zero_of_neutral_row M i a (hLower.trans_le hFront) hHeight hNeutral)
  have hBZero := (B.exists_periodBarTiling M 0 hOrdered (hDiv 0)).charge_eq_zero
  have hZero : finiteRegionCharge (auxiliaryBarPalette M c d) (B.finsetCells \ A) = 0 := by
    apply (auxiliaryBarPalette_zeroCharge_iff M c d hcd _).mpr
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hA, hBZero, hAZero, sub_zero]
  let cells (_ : Unit) := B
  let holes (_ : Unit) : Finset (Fin n) := Finset.univ
  let hole (_ : Unit) (j : Fin n) := arrayFootprint i (placed j) scale
  have hCells : cohortPuncturedCells cells holes hole = B.finsetCells \ A := by
    simp [cohortPuncturedCells, cells, holes, hole, A, arrayRowBase]
  obtain ⟨cover⟩ := fill cells holes hole (by simp) (fun _ => by simpa [holes] using hn)
    (fun t s h => (h (Subsingleton.elim t s)).elim)
    (fun _ j => (Int.ofNat_le.mpr ((le_max_right lower fat).trans (le_max_left _ _))).trans (hRoom j))
    (fun _ j _ t => by
      change (aMin : ℤ) ≤ (arrayFootprint i (placed j) scale).upper t - _ ∧ _
      rw [arrayFootprint_width]
      have ht : 1 ≤ (deleteAxisBox i (placed j).tile.val t : ℕ) := (deleteAxisBox i (placed j).tile.val t).pos
      have hT : (deleteAxisBox i (placed j).tile.val t : ℕ) ≤ (M : ℕ) :=
        Nat.le_of_dvd M.pos (hM (placed j).tile.val (placed j).tile.property (i.succAbove t))
      exact ⟨Int.ofNat_le.mpr (hScaleMin.trans (by simpa only [mul_one] using Nat.mul_le_mul_left scale ht)),
        Int.ofNat_le.mpr (Nat.mul_le_mul_left scale hT)⟩)
    (fun _ j _ t => hInside j t) (fun _ _ _ _ _ hj => hSep _ _ hj)
    () (fun t => by cases t; exact Relation.ReflTransGen.refl) (hCells.symm ▸ hZero)
  let U : AuxiliaryBasePrimitiveCover M upper bound ((∅ ∪ B.finsetCells) \ A) :=
    cover.castRegion (hCells.trans (by rw [Finset.empty_union]))
  have hFront' : (lower : ℤ) ≤ k := Int.ofNat_le.mpr hFront
  have hRear' : (k : ℤ) + (upper : ℤ) ≤ height := by exact_mod_cast hRear
  obtain ⟨exports, hSupport, hApart, hContain, hTile, hCharge⟩ :=
    compile i start (start + (k : ℤ)) height bound B.finsetCells ∅ B.finsetCells A core U
      (by omega) (by omega)
      hPeriod (by simp) (by simp) (by simpa using hA)
      (by simpa using FiniteRegionTiling.empty (deleteAxisPalette P i))
  have hOut := row_literalTail_eq i scale height start placed hRowHeight (by omega)
  have hEmpty : literalPrefixRegion i start (start + (k : ℤ)) ∅ = ∅ := by
    ext u
    simp [literalPrefixRegion, mem_extrudedRegion]
  rw [hEmpty, Finset.empty_union, hOut] at hTile
  have hUpperBase : (∅ ∪ B.finsetCells) \ A = B.finsetCells \ A := by rw [Finset.empty_union]
  let R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
      (B.finsetCells \ A) :=
    ⟨U.castRegion hUpperBase, exports, hSupport, hApart, by simpa using hContain, by simpa using hCharge⟩
  exact ⟨placed, hPlaced, hInside, hSep, R, hTile⟩

/-- At one literal positive height, replace a placed row by a row of the
same period-base charge. The initial footprint is exactly the prepared
cohort input. The new array anchors are chosen inside the actual cap room.
Taking the requested output to be empty gives the neutral death block. -/
theorem exists_positiveArrayRowReplacement_four_atScale (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (lower upper scale : ℕ)
    (hScale : Nat.ModEq (M : ℕ) scale 1)
    (converter : LiteralCohortConverterAtScale P M i lower upper scale)
    (shellBound coreBound outputBound : ℕ) :
    ∃ fat margin bound : ℕ, 0 < fat ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {Lyt : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch Lyt}
        (X : ProtectedCohortExterior Lyt branch)
        (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window),
        Fintype.card X.Slot ≤ shellBound → Fintype.card (X.UpperSlot chart) ≤ coreBound →
        (fat : ℤ) ≤ g →
        ∀ (root cap : V), (∀ v, Relation.ReflTransGen Lyt.roomAdjacent root v) →
        ∀ {n m : ℕ}, m ≤ outputBound → ∀ (a : Fin n → Atom P) (b : Fin m → Atom P)
          (start : ℤ) (k height : ℕ),
        (∀ j, (a j).height = k) → (∀ j, (b j).height = k) →
        X.physicalInput = arrayRowBase i scale a →
        Pairwise (fun j t => Disjoint (arrayFootprint i (a j) scale).finsetCells
          (arrayFootprint i (a t) scale).finsetCells) →
        (∑ j, footprintCharge M i (a j)) = (∑ j, footprintCharge M i (b j)) →
        lower ≤ k → k + upper ≤ height → (M : ℕ) ∣ height →
        CohortCoreCover M lower X.lowerCore → finiteRegionCharge (periodPalette M) X.arena = 0 →
        (∀ t, (footprintPackingWidth M scale margin m : ℤ) ≤
          (Lyt.roomCore cap).upper t - (Lyt.roomCore cap).lower t) →
        ∃ placed : Fin m → Atom P,
          (∀ j, (placed j).tile = (b j).tile ∧ (placed j).height = (b j).height ∧
            ∀ t, Int.ModEq (M : ℤ) ((placed j).anchor t) ((b j).anchor t)) ∧
          (∀ j t, (Lyt.roomCore cap).lower t + (margin : ℤ) ≤ (arrayFootprint i (placed j) scale).lower t ∧
            (arrayFootprint i (placed j) scale).upper t + (margin : ℤ) ≤ (Lyt.roomCore cap).upper t) ∧
          Pairwise (fun j t => (arrayFootprint i (placed j) scale).SeparatedBy
            (arrayFootprint i (placed t) scale) (margin : ℤ)) ∧
          ∃ R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
            (X.inner \ arrayRowBase i scale placed),
          FiniteRegionTiling P (extrudedRegion i start height X.arena \
            ((arrayInputPrefix Finset.univ i scale start a ∪
              arrayOutputTail Finset.univ i scale start height placed) ∪ R.region)) := by
  classical
  obtain ⟨fat, margin, bound, hFat, compile⟩ := converter shellBound coreBound outputBound
  refine ⟨fat, margin, bound, hFat, ?_⟩
  intro V E I _ _ _ g Lyt branch X chart hShell hCore hGap root cap hConn n m hm a b start k height
    hHeightA hHeightB hInput hApart hEq hFront hRear hPeriod core hArena hRoom
  obtain ⟨placed, hPlaced, hInside, hSep, hPositive, hCharge⟩ :=
    exists_positiveFootprintPlacement M i hM m scale margin hScale (Lyt.roomCore cap) b hRoom
  have hPlacedHeight (j : Fin m) : (placed j).height = k := (hPlaced j).2.1.trans (hHeightB j)
  have hInputPositive : FiniteRegionTiling (deleteAxisPalette P i) X.physicalInput := by
    rw [hInput, arrayRowBase]
    apply FiniteRegionTiling.biUnion
    · exact fun _ _ _ _ he => hApart he
    · exact fun j _ => arrayFootprint_positive i (a j) scale
  have hInputCharge : finiteRegionCharge (periodPalette M) X.physicalInput =
      ∑ j, footprintCharge M i (a j) := by
    rw [hInput, arrayRowBase]
    calc
      _ = ∑ j, finiteRegionCharge (periodPalette M) (arrayFootprint i (a j) scale).finsetCells := by
        conv_lhs => unfold finiteRegionCharge
        rw [Finset.sum_biUnion (fun _ _ _ _ he => hApart he)]
        rfl
      _ = _ := by simp_rw [arrayFootprint_charge M i _ scale hScale]
  let A : PhysicalCohortArrayPattern P M i X.physicalInput (Lyt.roomCore cap)
      scale margin (start + (k : ℤ) - start).toNat outputBound :=
    ⟨m, hm, placed, by simpa using hPlacedHeight, hInside, hSep, hPositive, hCharge.trans
      (hEq.symm.trans hInputCharge.symm)⟩
  have hFront' : (lower : ℤ) ≤ k := Int.ofNat_le.mpr hFront
  have hRear' : (k : ℤ) + (upper : ℤ) ≤ height := by exact_mod_cast hRear
  obtain ⟨cover, exports, hSupport, hDisj, hSub, hTile, hExportCharge⟩ :=
    compile X chart hShell hCore hGap root cap hConn start (start + (k : ℤ)) height margin le_rfl
      (by omega) (by omega) hPeriod core hInputPositive.charge_eq_zero hArena A
  let R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
      (X.inner \ arrayRowBase i scale placed) := ⟨cover, exports, hSupport, hDisj, hSub, hExportCharge⟩
  change FiniteRegionTiling P (extrudedRegion i start height X.arena \
    ((literalPrefixRegion i start (start + (k : ℤ)) X.physicalInput ∪
      literalTailRegion i (start + (k : ℤ)) (start + (height : ℤ)) (arrayRowBase i scale placed)) ∪
      R.region)) at hTile
  rw [hInput, row_literalPrefix_eq i scale start a hHeightA,
    row_literalTail_eq i scale height start placed hPlacedHeight (by omega)] at hTile
  exact ⟨placed, hPlaced, hInside, hSep, R, hTile⟩

/-- Choose a common scale and positively replace a single placed array row. -/
theorem exists_positiveArrayRowReplacement_four (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (shellBound coreBound outputBound : ℕ) :
    ∃ lower upper scale fat margin bound : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < scale ∧ 0 < fat ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {Lyt : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch Lyt}
        (X : ProtectedCohortExterior Lyt branch)
        (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window),
        Fintype.card X.Slot ≤ shellBound → Fintype.card (X.UpperSlot chart) ≤ coreBound →
        (fat : ℤ) ≤ g →
        ∀ (root cap : V), (∀ v, Relation.ReflTransGen Lyt.roomAdjacent root v) →
        ∀ {n m : ℕ}, m ≤ outputBound → ∀ (a : Fin n → Atom P) (b : Fin m → Atom P)
          (start : ℤ) (k height : ℕ),
        (∀ j, (a j).height = k) → (∀ j, (b j).height = k) →
        X.physicalInput = arrayRowBase i scale a →
        Pairwise (fun j t => Disjoint (arrayFootprint i (a j) scale).finsetCells
          (arrayFootprint i (a t) scale).finsetCells) →
        (∑ j, footprintCharge M i (a j)) = (∑ j, footprintCharge M i (b j)) →
        lower ≤ k → k + upper ≤ height → (M : ℕ) ∣ height →
        CohortCoreCover M lower X.lowerCore → finiteRegionCharge (periodPalette M) X.arena = 0 →
        (∀ t, (footprintPackingWidth M scale margin m : ℤ) ≤
          (Lyt.roomCore cap).upper t - (Lyt.roomCore cap).lower t) →
        ∃ placed : Fin m → Atom P,
          (∀ j, (placed j).tile = (b j).tile ∧ (placed j).height = (b j).height ∧
            ∀ t, Int.ModEq (M : ℤ) ((placed j).anchor t) ((b j).anchor t)) ∧
          (∀ j t, (Lyt.roomCore cap).lower t + (margin : ℤ) ≤ (arrayFootprint i (placed j) scale).lower t ∧
            (arrayFootprint i (placed j) scale).upper t + (margin : ℤ) ≤ (Lyt.roomCore cap).upper t) ∧
          Pairwise (fun j t => (arrayFootprint i (placed j) scale).SeparatedBy
            (arrayFootprint i (placed t) scale) (margin : ℤ)) ∧
          ∃ R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
            (X.inner \ arrayRowBase i scale placed),
          FiniteRegionTiling P (extrudedRegion i start height X.arena \
            ((arrayInputPrefix Finset.univ i scale start a ∪
              arrayOutputTail Finset.univ i scale start height placed) ∪ R.region)) := by
  obtain ⟨lower, upper, scale, hL, hU, hScalePos, _, hPhase, converter⟩ :=
    hP.exists_uniform_positiveLiteralCohortConverter_of_actualChart_scaleFirst M i hM 0
  obtain ⟨fat, margin, bound, hFat, place⟩ :=
    exists_positiveArrayRowReplacement_four_atScale M i hM lower upper scale hPhase converter shellBound coreBound outputBound
  exact ⟨lower, upper, scale, fat, margin, bound, hL, hU, hScalePos, hFat, hPhase, place⟩

/-- Extend an active block through an ambient chart while protecting full
stationary columns. Its projected exterior is lifted through the same
periodic interval. All active boundary and export cells are kept verbatim. -/
theorem groupedArrayBlock_extend_with_stationary_columns
    (i : Fin 4) (start : ℤ) (height : ℕ) (base arena stationary : Finset (Site 3))
    (excluded : Finset (Site 4))
    (hA : arena ⊆ base) (hS : stationary ⊆ base) (hSep : Disjoint arena stationary)
    (hO : excluded ⊆ extrudedRegion i start height arena)
    (hH : ∀ R ∈ P, (R i : ℕ) ∣ height)
    (exterior : FiniteRegionTiling (deleteAxisPalette P i) (base \ (arena ∪ stationary)))
    (active : FiniteRegionTiling P (extrudedRegion i start height arena \ excluded)) :
    FiniteRegionTiling P
      (extrudedRegion i start height base \ (excluded ∪ extrudedRegion i start height stationary)) := by
  let A := extrudedRegion i start height arena \ excluded
  let B := extrudedRegion i start height (base \ (arena ∪ stationary))
  have hBaseSep : Disjoint (base \ (arena ∪ stationary)) arena :=
    Finset.sdiff_disjoint.mono_right Finset.subset_union_left
  have hDis : Disjoint A B :=
    (extrudedRegion_disjoint i start height hBaseSep).symm.mono_left Finset.sdiff_subset
  have hPartition : A ∪ B =
      extrudedRegion i start height base \ (excluded ∪ extrudedRegion i start height stationary) := by
    ext u
    have ha := @hA (i.removeNth u)
    have hs := @hS (i.removeNth u)
    have hns : ¬ (i.removeNth u ∈ arena ∧ i.removeNth u ∈ stationary) :=
      fun h => Finset.disjoint_left.mp hSep h.1 h.2
    have ho := @hO u
    simp only [A, B, Finset.mem_union, Finset.mem_sdiff, mem_extrudedRegion] at ho ⊢
    tauto
  exact hPartition ▸ active.union (exterior.extruded i start height hH) hDis

/-- A stationary indexed row leaves precisely its original incoming
prefixes and outgoing tails, even when its heights vary with the index. -/
theorem stationaryArrayColumns_eq_boundaries {n : ℕ} (i : Fin 4) (scale height : ℕ)
    (start : ℤ) (a : Fin n → Atom P) (hFit : ∀ j, (a j).height ≤ height) :
    extrudedRegion i start height (arrayRowBase i scale a) =
      arrayInputPrefix Finset.univ i scale start a ∪ arrayOutputTail Finset.univ i scale start height a := by
  rw [arrayRowBase, extrudedRegion_biUnion]
  ext u
  simp only [arrayInputPrefix, arrayOutputTail, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  have pair (j : Fin n) :=
    (extrudedRegion_append i (arrayFootprint i (a j) scale).finsetCells start
      (a j).height (height - (a j).height)).2
  simp_rw [Nat.add_sub_of_le (hFit _)] at pair
  constructor
  · rintro ⟨j, hj⟩
    rw [← pair j, Finset.mem_union] at hj
    exact hj.elim (fun h => Or.inl ⟨j, h⟩) (fun h => Or.inr ⟨j, h⟩)
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨j, pair j ▸ Finset.mem_union_left _ hj⟩
    · exact ⟨j, pair j ▸ Finset.mem_union_right _ hj⟩

end ContinuousRectangleTilings.ProjectedArray
