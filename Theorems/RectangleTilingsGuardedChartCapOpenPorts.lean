import Theorems.RectangleTilingsCountedCollaredCapCore
import Theorems.RectangleTilingsPreparedCollaredCapPorts
import Theorems.RectangleTilingsIndependentFarOutletSplit

/-! Select and protect the physical array in the same cap that emits the literal ports. -/

set_option autoImplicit false
set_option maxHeartbeats 22000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical

private theorem cap_biUnion_disjSum {ι κ α : Type*} [DecidableEq α] (I : Finset ι) (J : Finset κ)
    (f : ι → Finset α) (g : κ → Finset α) :
    (I.disjSum J).biUnion (Sum.elim f g) = I.biUnion f ∪ J.biUnion g := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_union]
  constructor
  · rintro ⟨q, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), hu⟩
    · exact Or.inl ⟨a, ha, hu⟩
    · exact Or.inr ⟨a, ha, hu⟩
  · rintro (⟨a, ha, hu⟩ | ⟨a, ha, hu⟩)
    · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, hu⟩
    · exact ⟨Sum.inr a, Or.inr ⟨a, ha, rfl⟩, hu⟩

/-- The actual selected array fits in the prescribed room and every literal
cap outlet clears its individual carriers, including at a normal endpoint. -/
theorem TwoAxisCondition.exists_guardedChartCapOpenPorts_onFixedRoom_far_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ aperture : ℕ, 0 < aperture ∧ floor ≤ aperture ∧
    ∀ pad : ℕ, 0 < pad →
    ∀ guard : ℤ, 0 ≤ guard →
    ∃ minScale capHeight : ℕ, ∃ radius : ℤ, 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount chartCount : ℕ, ∃ fat arrayBound portBound : ℕ, 0 < fat ∧
    ∀ arrayGap : ℕ, ∀ space : ℤ, 0 ≤ space → ∀ far : ℕ, pad ≤ far → ∃ roomFloor : ℕ,
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3),
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    let physical := I.biUnion fun p => (F p).finsetCells
    I.card ≤ capCount → (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    (∀ p ∈ I, ∀ j, (pad : ℤ) ≤ (E p).upper j - (E p).lower j) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max pad far : ℕ) : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    ∀ (chart : ExteriorFatChart fat core) (mark : Fin chart.count) (room : HalfOpenLatticeBox 3),
    chart.count ≤ chartCount → room.IsNestedIn (chart.cell mark) →
    (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (far ≤ pad ∨ ∀ j, (far : ℤ) ≤ room.lower j - B.lower j) →
    ∀ (start : ℤ) (height : ℕ), capHeight ≤ height →
    ∀ (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    (∀ (q : ↥I) (p : Fin (S q).count), let j := (S q).normal p
      (pad : ℤ) ≤ ((S q).box p).upper j - ((S q).box p).lower j ∧
      B.lower j + (pad : ℤ) ≤ ((S q).box p).lower j ∧ ((S q).box p).upper j + (pad : ℤ) ≤ B.upper j ∧
      ((far : ℤ) ≤ ((S q).box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - ((S q).box p).upper j)) →
    (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
    ∃ U : ArrayBoundary P movie scale, ∃ channels : Finset (Site 4),
    ∃ T : LiteralMoviePorts M movie (start + (height : ℤ)) (aperture + (M : ℕ)) portBound true channels,
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let body := extrudedRegion movie start height (B.finsetCells \ (physical ∪ U.footprintSupport))
    0 < T.count ∧
    U.carriers.card ≤ arrayBound ∧
    (∀ p ∈ U.carriers, U.height p = height) ∧
    (∀ p ∈ U.carriers, (box p).IsNestedIn room) ∧
    (∀ p ∈ U.carriers, ∀ j, room.lower j + (arrayGap : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (arrayGap : ℤ) ≤ room.upper j) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (arrayGap : ℤ)) ∧
    (∀ p j, j ≠ T.normal p → (aperture : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) ∧
    Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) guard) ∧
    (∀ p q, q ∈ I → (T.footprint p).SeparatedBy (F q) space) ∧
    (∀ p q, q ∈ U.carriers → (T.footprint p).SeparatedBy (box q) space) ∧
    (∀ p (q : ↥I), (S q).count = 0 → (T.footprint p).SeparatedBy (E q.val) 0) ∧
    (∀ p j, movie.succAbove j ≠ T.normal p →
      B.lower j + guard ≤ (T.footprint p).lower j ∧ (T.footprint p).upper j + guard ≤ B.upper j) ∧
    (∀ p j, movie.succAbove j = T.normal p →
      (pad : ℤ) ≤ (T.footprint p).upper j - (T.footprint p).lower j ∧
      ((T.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (T.footprint p).lower j - B.lower j) ∧
      ((T.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (T.footprint p).upper j) ∧
      ((far : ℤ) ≤ (T.footprint p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (T.footprint p).upper j)) ∧
    U.footprintSupport ⊆ B.finsetCells ∧ Disjoint U.footprintSupport physical ∧
    channels ⊆ body ∧ FiniteRegionTiling P (body \ channels) := by
  classical
  obtain ⟨aperture, hAperture, hFloor, prepare⟩ := hP.exists_preparedCollaredCapPorts_far_four M hM floor
  refine ⟨aperture, hAperture, hFloor, ?_⟩
  intro pad hPad guard hGuard
  obtain ⟨portHeight, radius, hRadius, prepare⟩ := prepare guard hGuard
  let w := (2 * radius + (M : ℤ)).toNat + 1
  let width := max w pad
  have hWide : 2 * radius + (M : ℤ) < (width : ℤ) := by
    have hn : 0 ≤ 2 * radius + (M : ℤ) := by positivity
    have h := Int.ofNat_le.mpr (le_max_left w pad)
    dsimp [w] at h
    rw [Int.toNat_of_nonneg hn] at h
    omega
  have hPadWidth : (pad : ℤ) ≤ width := Int.ofNat_le.mpr (le_max_right _ _)
  obtain ⟨minimum, hMinimum, select⟩ :=
    hP.exists_countedCollaredCapCore_four M hM movie radius hRadius.le pad width
      (hPad.trans_le (le_max_right _ _))
  refine ⟨minimum, max minimum portHeight, radius, hMinimum, hRadius, ?_⟩
  intro scale hScale hPhase capCount chartCount
  obtain ⟨bound, fat, limit, hFat, select⟩ := select scale hScale hPhase capCount chartCount
  let portBound := 2 * limit + 6 * (capCount + bound)
  refine ⟨fat, bound, portBound, hFat, ?_⟩
  intro arrayGap space hSpace far hPadFar
  let demand := (space + 2 * radius + (M : ℤ)).toNat
  let shoulder := (demand + minimum + pad + 1) * (M : ℕ)
  have hDemand : (demand : ℤ) = space + 2 * radius + (M : ℤ) :=
    Int.toNat_of_nonneg (by positivity)
  have hShoulder : demand + minimum + pad + 1 ≤ shoulder := Nat.le_mul_of_pos_right _ M.pos
  have hReach : space + 2 * radius + (M : ℤ) < (shoulder : ℤ) := by
    rw [← hDemand]
    exact Int.ofNat_lt.mpr (by omega)
  obtain ⟨roomFloor, select⟩ := select arrayGap shoulder
    (by omega) (by omega) (dvd_mul_left _ _) space hSpace hReach
  refine ⟨roomFloor, ?_⟩
  intro ι I B E F core physical hCount hF hE hSep hEW hSpan hZero chart mark room hChart hRoom hRoomW hRoomFar
    start height hHeight S hSMargin hOutside
  have hFSub (p : ι) (hp : p ∈ I) := (hF p hp).finsetCells_subset
  have hESub (p : ι) (hp : p ∈ I) := (hE p hp).finsetCells_subset
  have hDiv (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hCore : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) core = 0 :=
    cap_core_projected_zero_of_neutral_collars (hP.deleteAxisPalette movie) M hDiv I B.finsetCells
      (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) hFSub hESub hSep
      (fun p hp => (S ⟨p, hp⟩).charge) hZero
  obtain ⟨U, hUCount, hUHeight, hUNest, hUGap, hUPair, hUSep, hUW, hUOutside,
    ⟨R, hRMargin⟩, H, hHPos, hHWidth⟩ :=
    select B I E hCount hE hSep hCore chart mark room start height hChart hRoom hRoomW
      ((le_max_left _ _).trans hHeight)
  let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
  let outer (p : ArrayCarrier P) := ambientColumnCollar room (box p) shoulder
  let K := I.disjSum U.carriers
  let big : ι ⊕ ArrayCarrier P → HalfOpenLatticeBox 3 := Sum.elim E outer
  let small : ι ⊕ ArrayCarrier P → HalfOpenLatticeBox 3 := Sum.elim F box
  have hRoomCore : room.finsetCells ⊆ core := hRoom.finsetCells_subset.trans (chart.cell_subset mark)
  have hRoomB (p : ArrayCarrier P) (hp : p ∈ U.carriers) : room.IsNestedIn B := by
    have hRoomPos (j : Fin 3) : room.lower j < room.upper j := by
      have h := hUW p hp j
      have hl := (hUNest p hp).2 j
      have hp := Int.ofNat_lt.mpr hPad
      omega
    exact HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hRoomPos (hRoomCore.trans Finset.sdiff_subset)
  have hOuterNest (p : ArrayCarrier P) (hp : p ∈ U.carriers) : (outer p).IsNestedIn B := fun j =>
    ⟨(hRoomB p hp j).1.trans ((hUNest p hp).2 j).1, ((hUNest p hp).2 j).2.1,
      ((hUNest p hp).2 j).2.2.trans (hRoomB p hp j).2.2⟩
  have hHeldNest (p : ArrayCarrier P) (hp : p ∈ U.carriers) : (box p).IsNestedIn room := fun j =>
    ⟨((hUNest p hp).2 j).1.trans ((hUNest p hp).1 j).1, ((hUNest p hp).1 j).2.1,
      ((hUNest p hp).1 j).2.2.trans ((hUNest p hp).2 j).2.2⟩
  have hCross (p : ι) (hp : p ∈ I) (q : ArrayCarrier P) (hq : q ∈ U.carriers) :
      Disjoint (E p).finsetCells (outer q).finsetCells := by
    have hd : Disjoint core (I.biUnion (fun p => (E p).finsetCells)) := Finset.sdiff_disjoint
    exact (hd.mono ((hUNest q hq).2.finsetCells_subset.trans hRoomCore)
      (Finset.subset_biUnion_of_mem (fun p => (E p).finsetCells) hp)).symm
  have hKNest (p : ι ⊕ ArrayCarrier P) (hp : p ∈ K) :
      (small p).IsNestedIn (big p) ∧ (big p).IsNestedIn B ∧ ∀ j, (big p).lower j < (big p).upper j := by
    cases p with
    | inl p =>
      have hp := Finset.inl_mem_disjSum.mp hp
      exact ⟨hF p hp, hE p hp, fun j => lt_of_sub_pos ((Int.ofNat_lt.mpr hPad).trans_le (hEW p hp j))⟩
    | inr p =>
      have hp := Finset.inr_mem_disjSum.mp hp
      exact ⟨(hUNest p hp).1, hOuterNest p hp, fun j => lt_of_sub_pos ((Int.ofNat_lt.mpr hPad).trans_le (hUW p hp j))⟩
  have hKDis : (K : Set (ι ⊕ ArrayCarrier P)).PairwiseDisjoint fun p => (big p).finsetCells := by
    intro p hp q hq hn
    rcases p with p | p <;> rcases q with q | q
    · exact hSep (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
        (fun h => hn (congrArg Sum.inl h))
    · exact hCross p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
    · exact (hCross q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)).symm
    · exact hUSep (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
        (fun h => hn (congrArg Sum.inr h))
  have hBigRead : K.biUnion (fun p => (big p).finsetCells) =
      I.biUnion (fun p => (E p).finsetCells) ∪ U.carriers.biUnion (fun p => (outer p).finsetCells) := by
    rw [show (fun p => (big p).finsetCells) =
      Sum.elim (fun p => (E p).finsetCells) (fun p => (outer p).finsetCells) from
        funext (fun p => by cases p <;> rfl)]
    exact cap_biUnion_disjSum I U.carriers (fun p => (E p).finsetCells) (fun p => (outer p).finsetCells)
  have hSmallRead : K.biUnion (fun p => (small p).finsetCells) = physical ∪ U.footprintSupport := by
    rw [show (fun p => (small p).finsetCells) =
      Sum.elim (fun p => (F p).finsetCells) (fun p => (box p).finsetCells) from
        funext (fun p => by cases p <;> rfl)]
    exact cap_biUnion_disjSum I U.carriers (fun p => (F p).finsetCells) (fun p => (box p).finsetCells)
  have hCoreRead : core \ U.carriers.biUnion (fun p => (outer p).finsetCells) =
      B.finsetCells \ K.biUnion (fun p => (big p).finsetCells) := by
    rw [hBigRead]
    ext u
    simp only [core, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hHMargin (p : Fin H.count) (j : Fin 3) :=
    H.boundaryGaps_of_inventoryComplement B I U.carriers E outer M width limit pad
      (Int.ofNat_lt.mpr hPad) hE hOuterNest hEW hUW hSep hUSep hCross
      (fun p j => hPadWidth.trans (hHWidth p j)) p j
  obtain ⟨cover, _, _, hWall, hWidth, hFar⟩ :=
    H.exists_wallSplit_with_indexed_minimum_splitMargins B (fun _ => pad) M.pos
      (hPad.trans_le (le_max_right _ _)) (fun _ => hPad) (hPad.trans_le hPadFar)
      (fun p => hPadWidth.trans (hHWidth p (H.normal p)))
      (Finset.sdiff_subset.trans Finset.sdiff_subset)
      (fun p => by simpa only [max_self] using hSpan (H.normal p))
      (fun p => hHMargin p (H.normal p))
  let C := cover.castRegion hCoreRead
  have hCPos : 0 < C.count := by
    let p : Fin H.count := ⟨0, hHPos⟩
    let u := (H.box p).lower
    have hu : u ∈ (H.box p).finsetCells := ((H.box p).mem_finsetCells_iff u).mpr fun j =>
      ⟨le_rfl, lt_of_sub_pos (lt_of_lt_of_le (Int.ofNat_lt.mpr (hPad.trans_le (le_max_right _ _))) (hHWidth p j))⟩
    have hu' := hCoreRead ▸ H.box_subset p hu
    rw [← C.cover] at hu'
    obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp hu'
    exact Nat.zero_lt_of_lt i.isLt
  let offset := roundUpMultiple (M : ℕ) radius
  obtain ⟨hd, hl, hu⟩ := roundUpMultiple_spec M.pos radius
  let baseline (p : Fin C.count) (j : Fin 3) := (C.box p).lower j + offset
  have hBaseline (p : Fin C.count) (j : Fin 3) (hj : j ≠ C.normal p) :
      (C.box p).lower j + radius ≤ baseline p j ∧ baseline p j + radius < (C.box p).upper j ∧
      (M : ℤ) ∣ baseline p j - (C.box p).lower j := by
    have hp := (C.geometry p).transverseFat j hj
    change radius ≤ offset at hl
    change offset < radius + (M : ℤ) at hu
    dsimp only [baseline]
    rw [add_sub_cancel_left]
    exact ⟨by omega, by omega, hd⟩
  let collars (p : ↥K) : CapCollarPrimitives P M movie start height radius space (big p.val) (small p.val) :=
    match p with
    | ⟨.inl q, hq⟩ => S ⟨q, Finset.inl_mem_disjSum.mp hq⟩
    | ⟨.inr q, hq⟩ => R ⟨q, Finset.inr_mem_disjSum.mp hq⟩
  have hKOut (p : ι ⊕ ArrayCarrier P) (hp : p ∈ K) (Q : HalfOpenLatticeBox 3) :
      Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (big p) 0 → Q.SeparatedBy (small p) space := by
    rcases p with p | p
    · exact hOutside p (Finset.inl_mem_disjSum.mp hp) Q
    · intro _ _
      exact hUOutside p (Finset.inr_mem_disjSum.mp hp) Q
  let slots := Σ p : ↥K, Fin (collars p).count
  have hPrimitive (p : Fin C.count ⊕ slots) :
      let j := Sum.elim C.normal (fun q => (collars q.1).normal q.2) p
      let Q := Sum.elim C.box (fun q => (collars q.1).box q.2) p
      (pad : ℤ) ≤ Q.upper j - Q.lower j ∧
      (Q.lower j = B.lower j ∨ (pad : ℤ) ≤ Q.lower j - B.lower j) ∧
      (Q.upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - Q.upper j) ∧
      ((far : ℤ) ≤ Q.lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - Q.upper j) := by
    rcases p with p | ⟨⟨p, hp⟩, q⟩
    · exact ⟨hWidth p, (hWall p).1, (hWall p).2, hFar p⟩
    · rcases p with p | p
      · dsimp only [Sum.elim_inr, collars]
        obtain ⟨hw, hl, hu, hf⟩ := hSMargin ⟨p, Finset.inl_mem_disjSum.mp hp⟩ q
        exact ⟨hw, Or.inr (by omega), Or.inr (by omega), hf⟩
      · dsimp only [Sum.elim_inr, collars]
        let p' : ↥U.carriers := ⟨p, Finset.inr_mem_disjSum.mp hp⟩
        obtain ⟨hw, hl, hu⟩ := hRMargin p' q
        have hB := hRoomB p p'.property ((R p').normal q)
        dsimp only [p'] at hw hl hu hB
        refine ⟨hw, Or.inr (by omega), Or.inr (by omega), Or.inl ?_⟩
        rcases hRoomFar with hf | hf
        · have h := Int.ofNat_le.mpr hf
          omega
        · have h := hf ((R p').normal q)
          dsimp only [p'] at h
          omega
  have hKCount : K.card ≤ capCount + bound := by
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hCount hUCount
  obtain ⟨channels, ports, hPortsPos, hWidths, hPair, hSafe, hAvoid, hTransverse, hNormal, hSub, hTile⟩ :=
    prepare K B big small movie start height width (2 * limit) (capCount + bound) pad space far
      C baseline collars hKCount ((le_max_right _ _).trans hHeight) hKNest hKDis hBaseline hKOut hPrimitive
  rw [hSmallRead] at hSub hTile
  refine ⟨U, channels, ports, hPortsPos hCPos, hUCount, hUHeight, hHeldNest,
    hUGap, hUPair, hWidths, hPair, ?_, ?_, ?_, hTransverse, hNormal, ?_, ?_, hSub, hTile⟩
  · intro p q hq
    exact hSafe p (.inl q) (Finset.inl_mem_disjSum.mpr hq)
  · intro p q hq
    exact hSafe p (.inr q) (Finset.inr_mem_disjSum.mpr hq)
  · intro p q hq
    exact hAvoid p ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩ hq
  · exact Finset.biUnion_subset.mpr (fun p hp =>
      (hUNest p hp).1.finsetCells_subset.trans ((hOuterNest p hp).finsetCells_subset))
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hCross p hp q hq)
      ((hF p hp).finsetCells_subset hv) ((hUNest q hq).1.finsetCells_subset hu)

theorem TwoAxisCondition.exists_guardedChartCapOpenPorts_onFixedRoom_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ aperture : ℕ, 0 < aperture ∧ floor ≤ aperture ∧
    ∀ pad : ℕ, 0 < pad →
    ∀ guard : ℤ, 0 ≤ guard →
    ∃ minScale capHeight : ℕ, ∃ radius : ℤ, 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount chartCount : ℕ, ∃ fat arrayBound portBound : ℕ, 0 < fat ∧
    ∀ arrayGap : ℕ, ∀ space : ℤ, 0 ≤ space → ∃ roomFloor : ℕ,
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3),
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    let physical := I.biUnion fun p => (F p).finsetCells
    I.card ≤ capCount → (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    (∀ p ∈ I, ∀ j, (pad : ℤ) ≤ (E p).upper j - (E p).lower j) →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    ∀ (chart : ExteriorFatChart fat core) (mark : Fin chart.count) (room : HalfOpenLatticeBox 3),
    chart.count ≤ chartCount → room.IsNestedIn (chart.cell mark) →
    (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    ∀ (start : ℤ) (height : ℕ), capHeight ≤ height →
    ∀ (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    (∀ (q : ↥I) (p : Fin (S q).count), let j := (S q).normal p
      (pad : ℤ) ≤ ((S q).box p).upper j - ((S q).box p).lower j ∧
      B.lower j + (pad : ℤ) ≤ ((S q).box p).lower j ∧ ((S q).box p).upper j + (pad : ℤ) ≤ B.upper j) →
    (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
    ∃ U : ArrayBoundary P movie scale, ∃ channels : Finset (Site 4),
    ∃ T : LiteralMoviePorts M movie (start + (height : ℤ)) (aperture + (M : ℕ)) portBound true channels,
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let body := extrudedRegion movie start height (B.finsetCells \ (physical ∪ U.footprintSupport))
    0 < T.count ∧
    U.carriers.card ≤ arrayBound ∧
    (∀ p ∈ U.carriers, U.height p = height) ∧
    (∀ p ∈ U.carriers, (box p).IsNestedIn room) ∧
    (∀ p ∈ U.carriers, ∀ j, room.lower j + (arrayGap : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (arrayGap : ℤ) ≤ room.upper j) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (arrayGap : ℤ)) ∧
    (∀ p j, j ≠ T.normal p → (aperture : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) ∧
    Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) guard) ∧
    (∀ p q, q ∈ I → (T.footprint p).SeparatedBy (F q) space) ∧
    (∀ p q, q ∈ U.carriers → (T.footprint p).SeparatedBy (box q) space) ∧
    (∀ p (q : ↥I), (S q).count = 0 → (T.footprint p).SeparatedBy (E q.val) 0) ∧
    (∀ p j, movie.succAbove j ≠ T.normal p →
      B.lower j + guard ≤ (T.footprint p).lower j ∧ (T.footprint p).upper j + guard ≤ B.upper j) ∧
    (∀ p j, movie.succAbove j = T.normal p →
      (pad : ℤ) ≤ (T.footprint p).upper j - (T.footprint p).lower j ∧
      ((T.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (T.footprint p).lower j - B.lower j) ∧
      ((T.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (T.footprint p).upper j) ∧
      ((pad : ℤ) ≤ (T.footprint p).lower j - B.lower j ∨ (pad : ℤ) ≤ B.upper j - (T.footprint p).upper j)) ∧
    U.footprintSupport ⊆ B.finsetCells ∧ Disjoint U.footprintSupport physical ∧
    channels ⊆ body ∧ FiniteRegionTiling P (body \ channels) := by
  obtain ⟨aperture, hAperture, hFloor, build⟩ :=
    hP.exists_guardedChartCapOpenPorts_onFixedRoom_far_four M hM movie floor
  refine ⟨aperture, hAperture, hFloor, ?_⟩
  intro pad hPad guard hGuard
  obtain ⟨minScale, capHeight, radius, hMin, hRadius, build⟩ := build pad hPad guard hGuard
  refine ⟨minScale, capHeight, radius, hMin, hRadius, ?_⟩
  intro scale hScale hPhase capCount chartCount
  obtain ⟨fat, arrayBound, portBound, hFat, build⟩ := build scale hScale hPhase capCount chartCount
  refine ⟨fat, arrayBound, portBound, hFat, ?_⟩
  intro arrayGap space hSpace
  obtain ⟨roomFloor, build⟩ := build arrayGap space hSpace pad le_rfl
  refine ⟨roomFloor, ?_⟩
  intro ι I B E F core physical hCount hF hE hSep hEW hSpan hZero chart mark room hChart hRoom hRoomW
    start height hHeight S hSMargin hOutside
  have hSpan' (j) : 2 * (pad : ℤ) + 2 * ((max pad pad : ℕ) : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j := by
    simp only [max_self]
    have hj := hSpan j
    omega
  exact build I B E F hCount hF hE hSep hEW hSpan' hZero chart mark room hChart hRoom hRoomW (Or.inl le_rfl)
    start height hHeight S (fun q p => by
      obtain ⟨hw, hl, hu⟩ := hSMargin q p
      exact ⟨hw, hl, hu, Or.inl (by omega)⟩) hOutside

end ContinuousRectangleTilings
