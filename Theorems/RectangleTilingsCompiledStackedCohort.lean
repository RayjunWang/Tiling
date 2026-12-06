import Theorems.RectangleTilingsStackedCohortPlacement
import Theorems.RectangleTilingsGroupedArrayConverters

/-! Compile the actual chart of a physical cohort without supplying cap arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped BigOperators

theorem ProtectedCohortExterior.exists_physicalInput_boxEnumeration
    {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
    {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
    (X : ProtectedCohortExterior L branch)
    (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window) :
    ∃ n : ℕ, n ≤ 2 * Fintype.card I ∧ ∃ B : Fin n → HalfOpenLatticeBox 3,
      Pairwise (fun j k => Disjoint (B j).finsetCells (B k).finsetCells) ∧
      (Finset.univ.biUnion fun j => (B j).finsetCells) = X.physicalInput := by
  classical
  let Slot := (t : I) × Fin (chart t).count
  let box (k : Slot) := (chart k.1).box k.2
  have hContained (k : Slot) : (box k).finsetCells ⊆ (branch k.1).input := by
    intro u hu
    rw [← (chart k.1).union_eq]
    exact Finset.mem_biUnion.mpr ⟨k.2, Finset.mem_univ _, hu⟩
  have hDisj : Pairwise (fun j k : Slot => Disjoint (box j).finsetCells (box k).finsetCells) := by
    rintro ⟨t, j⟩ ⟨s, k⟩ h
    by_cases he : t = s
    · subst s
      exact (chart t).disjoint (fun hh => h (congrArg (Sigma.mk t) hh))
    · have ho := X.outerDisjoint (fun h' => he (Sum.inl.inj (Option.some.inj h')) :
          (some (.inl t) : CohortExteriorPiece I) ≠ some (.inl s))
      exact ho.mono ((hContained ⟨t, j⟩).trans Finset.subset_union_left)
        ((hContained ⟨s, k⟩).trans Finset.subset_union_left)
  let e := (Fintype.equivFin Slot).symm
  refine ⟨_, ?_, box ∘ e, fun _ _ h => hDisj (fun he => h (e.injective he)), ?_⟩
  · have h : Fintype.card Slot = ∑ t : I, (chart t).count := by simp [Slot, Fintype.card_sigma]
    rw [h]
    calc
      _ ≤ ∑ _t : I, 2 := Finset.sum_le_sum (fun t _ => (chart t).count_le)
      _ = _ := by simp [mul_comm]
  · ext u
    simp only [ProtectedCohortExterior.physicalInput, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(e j).1, hContained (e j) hj⟩
    · rintro ⟨t, ht⟩
      rw [← (chart t).union_eq] at ht
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
      exact ⟨e.symm ⟨t, j⟩, by simpa only [Equiv.apply_symm_apply] using hj⟩

/-- Count all literal rectangular pieces of an arena before choosing
the locations of its endpoints or lengths of its straight corridors. -/
theorem ProtectedCohortExterior.exists_arena_boxEnumeration
    {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
    {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
    (X : ProtectedCohortExterior L branch)
    (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window) :
    ∃ n : ℕ, n ≤ Fintype.card V + Fintype.card E + 4 * Fintype.card I ∧
      ∃ B : Fin n → HalfOpenLatticeBox 3,
        (Finset.univ.biUnion fun j => (B j).finsetCells) = X.arena := by
  classical
  obtain ⟨m, hm, H, _, hH⟩ := X.exists_physicalInput_boxEnumeration chart
  let Tag := (V ⊕ E) ⊕ (Fin m ⊕ (I ⊕ I))
  let box : Tag → HalfOpenLatticeBox 3 :=
    Sum.elim L.outerBox (Sum.elim H (Sum.elim (fun t => (branch t).arm) (fun t => (branch t).outerLink)))
  have hCard : Fintype.card Tag ≤ Fintype.card V + Fintype.card E + 4 * Fintype.card I := by
    simp [Tag]
    omega
  let e := (Fintype.equivFin Tag).symm
  refine ⟨Fintype.card Tag, hCard, box ∘ e, ?_⟩
  ext u
  have hm' : u ∈ X.physicalInput ↔ ∃ j, u ∈ (H j).finsetCells := by
    rw [← hH]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hn : u ∈ L.arena ↔ ∃ j, u ∈ (L.outerBox j).finsetCells := by
    simp only [ProtectedNetworkLayout.arena, Finset.mem_biUnion, Finset.mem_univ, true_and]
  have ha : u ∈ X.arena ↔ u ∈ L.arena ∨ u ∈ X.physicalInput ∨
      (∃ t, u ∈ (branch t).arm.finsetCells) ∨ (∃ t, u ∈ (branch t).outerLink.finsetCells) := by
    simp only [ProtectedCohortExterior.arena, ProtectedCohortExterior.physicalInput, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      rcases p with _ | (t | t)
      · exact Or.inl hp
      · rcases Finset.mem_union.mp hp with h | h
        · exact Or.inr (Or.inl ⟨t, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨t, hp⟩))
    · rintro (h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, h⟩)
      · exact ⟨none, h⟩
      · exact ⟨some (.inl t), Finset.mem_union_left _ h⟩
      · exact ⟨some (.inl t), Finset.mem_union_right _ h⟩
      · exact ⟨some (.inr t), h⟩
  rw [ha, hm', hn]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨j, hj⟩
    generalize he : e j = t at hj
    rcases t with v | (v | (v | v))
    · exact Or.inl ⟨v, hj⟩
    · exact Or.inr (Or.inl ⟨v, hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, hj⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v, hj⟩))
  · have hTag (t : Tag) (ht : u ∈ (box t).finsetCells) :
        ∃ j, u ∈ (box (e j)).finsetCells := ⟨e.symm t, by simpa only [Equiv.apply_symm_apply] using ht⟩
    rintro (⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩)
    · exact hTag (.inl v) hv
    · exact hTag (.inr (.inl v)) hv
    · exact hTag (.inr (.inr (.inl v))) hv
    · exact hTag (.inr (.inr (.inr v))) hv

/-- From the actual physical input chart and projected charge balance, choose
the output array inventory itself and positively fill the literal cohort.
The array, export, and size bounds precede the positions and event heights. -/
theorem TwoAxisCondition.exists_uniform_positiveCohort_of_balanced_charts {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (terminalBound shellBound coreBound : ℕ) :
    ∃ lower upper scale fat margin room arrayBound exportBound : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < scale ∧ 0 < fat ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {Lyt : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch Lyt}
        (X : ProtectedCohortExterior Lyt branch)
        (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window),
        Fintype.card I ≤ terminalBound → Fintype.card X.Slot ≤ shellBound →
        Fintype.card (X.UpperSlot chart) ≤ coreBound → (fat : ℤ) ≤ g →
        ∀ (root cap : V), (∀ v, Relation.ReflTransGen Lyt.roomAdjacent root v) →
        (∀ j, (room : ℤ) ≤ (Lyt.roomCore cap).upper j - (Lyt.roomCore cap).lower j) →
        ∀ (start cut : ℤ) (height : ℕ),
        start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) →
        (M : ℕ) ∣ height → CohortCoreCover M lower X.lowerCore →
        finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) X.physicalInput = 0 →
        finiteRegionCharge (periodPalette M) X.arena = 0 →
        ∃ A : PhysicalCohortArrayPattern P M i X.physicalInput (Lyt.roomCore cap)
          scale margin (cut - start).toNat arrayBound,
        ∃ R : GroupedArrayTopExports P M i upper exportBound cut (start + (height : ℤ)) (X.inner \ A.region),
          FiniteRegionTiling P (extrudedRegion i start height X.arena \
            ((literalPrefixRegion i start cut X.physicalInput ∪
              literalTailRegion i cut (start + (height : ℤ)) A.region) ∪ R.region)) := by
  obtain ⟨K, place⟩ := exists_uniform_networkOutput_arrays M i hM (2 * terminalBound)
  obtain ⟨lower, upper, scale, fat, margin, bound, hL, hU, hScalePos, hFat, hScale, compile⟩ :=
    hP.exists_uniform_positiveLiteralCohortConverter_of_actualChart M i hM shellBound coreBound K
  let room := footprintPackingWidth M scale margin K
  refine ⟨lower, upper, scale, fat, margin, room, K, bound, hL, hU, hScalePos, hFat, hScale, ?_⟩
  intro V E I _ _ _ g Lyt branch X chart hCount hShell hCore hG root cap hConn hRoom
    start cut height hBefore hAfter hH core hInput hArena
  obtain ⟨n, hn, B, hB, hCover⟩ := X.exists_physicalInput_boxEnumeration chart
  obtain ⟨k, hk, atoms, ht, hc, hd, hPos, hQ⟩ := place n
    (hn.trans (Nat.mul_le_mul_left 2 hCount)) B (fun _ _ _ _ he => hB he) X.physicalInput
    (congrArg (finiteRegionCharge (periodPalette M)) hCover.symm) hInput
    scale margin (cut - start).toNat (Lyt.roomCore cap) hScale hRoom
  let A : PhysicalCohortArrayPattern P M i X.physicalInput (Lyt.roomCore cap)
      scale margin (cut - start).toNat K := ⟨k, hk, atoms, ht, hc, hd, hPos, hQ⟩
  obtain ⟨cover, exports, hs, hD, hS, hTile, hCharge⟩ := compile X chart hShell hCore hG root cap hConn
    start cut height margin le_rfl hBefore hAfter hH core hInput hArena A
  let R : GroupedArrayTopExports P M i upper bound cut (start + (height : ℤ)) (X.inner \ A.region) :=
    ⟨cover, exports, hs, hD, hS, hCharge⟩
  exact ⟨A, R, hTile⟩

/-- Direct positive physical cohort conversion. The geometric pads, cap
room, and export count follow from bounds fixed before positioning the
physical footprints. The only charge premise is the signed sum of the
literal ending F and starting G footprints at this prescribed cut. -/
theorem TwoAxisCondition.exists_positiveStackedCohort_from_physical_footprints {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (n : ℕ) :
    ∃ lower upper scale fat margin room arrayBound exportBound : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < scale ∧ 0 < fat ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ∀ (T clearance minSpan width : ℕ) (_hT : 0 < T),
      max lower (max fat room) ≤ T → (M : ℕ) ∣ T → T ≤ minSpan →
      ∀ (work ambient : HalfOpenLatticeBox 3) (F : Fin (n + 1) → HalfOpenLatticeBox 3)
        (f : Fin (n + 1) → Fin 3 → ℕ) (axis : Fin (n + 1) → Fin 3),
      (∀ t, axis t ≠ 2) → (∀ t, (F t).IsNestedIn work) →
      (∀ t j, (F t).upper j - (F t).lower j = (f t j : ℤ)) →
      (∀ t j, f t j ≤ width) →
      (∀ t j, 3 * T + (n + 2) * (4 * T) + clearance ≤ f t j) →
      (∀ j, ambient.lower j ≤ work.lower j) →
      (∀ j, work.upper j + 8 * (T : ℤ) ≤ ambient.upper j) →
      let Q := ContinuousRectangleTilings.deleteAxisPalette P i
      let nativeBound := 2 * width + T + (M : ℕ)
      let budget := nativeBound + stackedEscapeExtra T minSpan (n + 1) nativeBound
      (∀ j, ((2 * budget : ℕ) : ℤ) ≤ work.upper j - work.lower j) →
      (Pairwise fun t u => ∃ j : Fin 3, (F t).upper j + 2 * (budget : ℤ) ≤ (F u).lower j ∨
        (F u).upper j + 2 * (budget : ℤ) ≤ (F t).lower j) →
      (∑ t, if axis t = 0 then finiteRegionCharge Q (F t).finsetCells
        else -finiteRegionCharge Q (F t).finsetCells) = 0 →
      ∀ (start cut : ℤ) (height : ℕ), start + (lower : ℤ) ≤ cut →
      cut + (upper : ℤ) ≤ start + (height : ℤ) → (M : ℕ) ∣ height →
      ∃ (W : PrivateCohortComb n) (order : Fin (n + 1) ≃ ↥(Finset.univ : Finset (Fin (n + 1))))
        (L : Fin (n + 1) → Fin 3 → ℕ) (reverse : Fin (n + 1) → Fin 3 → Bool),
        let src (t : Fin (n + 1)) := (order t).val
        let Lyt := W.physicalWithEntrances T _hT (axis ∘ src) (fun t => reverse (src t) (axis (src t)))
        ∃ (branch : Fin (n + 1) → CohortTerminalBranch Lyt) (X : ProtectedCohortExterior Lyt branch),
          X.arena ⊆ ambient.finsetCells ∧ finiteRegionCharge (periodPalette M) X.arena = 0 ∧
          (∀ t, (branch t).input = if axis (src t) = 0 then (F (src t)).finsetCells
            else (openCornerArenas (openCornerAnchor (F (src t)) (reverse (src t))) (reverse (src t))
              (f (src t)) (L (src t))).gTerminal) ∧
          ∃ A : PhysicalCohortArrayPattern P M i X.physicalInput (Lyt.roomCore (PrivateCohortComb.spine 0))
            scale margin (cut - start).toNat arrayBound,
          ∃ R : GroupedArrayTopExports P M i upper exportBound cut (start + (height : ℤ)) (X.inner \ A.region),
            FiniteRegionTiling P (extrudedRegion i start height X.arena \
              ((literalPrefixRegion i start cut X.physicalInput ∪
                literalTailRegion i cut (start + (height : ℤ)) A.region) ∪ R.region)) := by
  classical
  let V := PrivateCohortComb.Room n
  let E := PrivateCohortComb.Link n
  let I := Fin (n + 1)
  let shellBound := 26 * Fintype.card V + 8 * Fintype.card E + 16 * Fintype.card I
  let coreBound := 7 * Fintype.card V + Fintype.card E + 4 * Fintype.card I
  obtain ⟨lower, upper, scale, fat, margin, room, K, b, hL, hU, hScalePos, hFat, hScale, compile⟩ :=
    hP.exists_uniform_positiveCohort_of_balanced_charts M i hM (Fintype.card I) shellBound coreBound
  refine ⟨lower, upper, scale, fat, margin, room, K, b, hL, hU, hScalePos, hFat, hScale, ?_⟩
  intro T clearance minSpan width hT hBound hMT hSpan work ambient F f axis hAxis hIn hSize hWidth hAperture hLow hHigh
    Q nativeBound budget hWork hGap hBalance start cut height hBefore hAfter hH
  obtain ⟨W, order, L, reverse, branch, X, hArena, hChart, hLengths, hPeriod, hPhysical⟩ :=
    exists_stackedCohortChart_from_physical_footprints n M work ambient F f axis T clearance minSpan width hT hSpan
      hAxis hIn hSize hWidth hAperture hLow hHigh hWork hGap
  let src (t : I) := (order t).val
  let Lyt := W.physicalWithEntrances T hT (axis ∘ src) (fun t => reverse (src t) (axis (src t)))
  let A (t : I) := openCornerArenas (openCornerAnchor (F (src t)) (reverse (src t))) (reverse (src t))
    (f (src t)) (L (src t))
  have hInput (t : I) : (branch t).input = if axis (src t) = 0 then (F (src t)).finsetCells else (A t).gTerminal :=
    (hPhysical t).2.2
  have hTex : Function.Bijective src := by
    refine ⟨fun _ _ h => order.injective (Subtype.ext h), ?_⟩
    intro t
    obtain ⟨j, hj⟩ := order.surjective ⟨t, Finset.mem_univ _⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  let signed (t : I) := if axis t = 0 then finiteRegionCharge Q (F t).finsetCells
    else -finiteRegionCharge Q (F t).finsetCells
  have hOne (t : I) : finiteRegionCharge Q (branch t).input = signed (src t) := by
    have hF (j : Fin 3) : f (src t) j ≤ L (src t) j :=
      (Nat.le_add_right _ _).trans ((hLengths (src t) j).2)
    rw [hInput t]
    unfold signed
    by_cases ht : axis (src t) = 0
    · simp [ht]
    · have hG := (openCornerArenas_projectedNeutral hP M hM i
        (openCornerAnchor (F (src t)) (reverse (src t))) (reverse (src t)) (f (src t)) (L (src t)) hF
        (fun j => (hLengths (src t) j).1)).2.2.2
      change finiteRegionCharge Q (A t).gTerminal = -finiteRegionCharge Q (A t).footprint.finsetCells at hG
      rw [(hPhysical t).1] at hG
      simpa [ht] using hG
  have hDisj : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (fun t => (branch t).input) := by
    intro t _ s _ h
    exact (X.outerDisjoint (fun he => h (Sum.inl.inj (Option.some.inj he)) :
      (some (.inl t) : CohortExteriorPiece I) ≠ some (.inl s))).mono
      Finset.subset_union_left Finset.subset_union_left
  have hZero : finiteRegionCharge Q X.physicalInput = 0 := by
    unfold ProtectedCohortExterior.physicalInput finiteRegionCharge
    rw [Finset.sum_biUnion hDisj]
    change (∑ t, finiteRegionCharge Q (branch t).input) = 0
    simp_rw [hOne]
    rw [Fintype.sum_bijective src hTex _ signed (fun _ => rfl)]
    exact hBalance
  let chart (t : I) := Classical.choice (hChart t)
  obtain ⟨hPeriodArena, hCore⟩ := hPeriod hMT
  obtain ⟨core⟩ := hCore lower ((le_max_left _ _).trans hBound)
  have hWide : ∀ j, (room : ℤ) ≤
      (Lyt.roomCore (PrivateCohortComb.spine 0)).upper j - (Lyt.roomCore (PrivateCohortComb.spine 0)).lower j := by
    intro j
    change (room : ℤ) ≤ (RectilinearNetworkSkeleton.placedGridCore T
      (W.roomSite (PrivateCohortComb.spine 0))).upper j -
      (RectilinearNetworkSkeleton.placedGridCore T (W.roomSite (PrivateCohortComb.spine 0))).lower j
    have h := Int.ofNat_le.mpr ((le_max_right fat room).trans ((le_max_right lower _).trans hBound))
    simp only [RectilinearNetworkSkeleton.placedGridCore]
    omega
  obtain ⟨output, R, hTile⟩ := compile X chart le_rfl (X.slot_card_le (Int.ofNat_lt.mpr hT))
    (X.upper_slot_card_le chart)
    (Int.ofNat_le.mpr ((le_max_left fat room).trans ((le_max_right lower _).trans hBound)))
    (PrivateCohortComb.spine 0) (PrivateCohortComb.spine 0)
    (W.physicalWithEntrances_connected T hT _ _) hWide start cut height hBefore hAfter hH
    core hZero hPeriodArena
  exact ⟨W, order, L, reverse, branch, X, hArena, hPeriodArena, hInput, output, R, hTile⟩

namespace PhysicalEndpointCohort

variable {ι : Type*}

def endings (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) : Finset ι := by
  classical
  exact S.filter fun t => level t + (len t : ℤ) = z ∧ 0 < len t

def starts (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) : Finset ι := by
  classical
  exact S.filter fun t => level t = z ∧ 0 < len t

abbrev Slot (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) :=
  ↥(endings S level len z) ⊕ ↥(starts S level len z)

def port {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {z : ℤ} : Slot S level len z → ι
  | .inl t => t.val
  | .inr t => t.val

def axis {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {z : ℤ} : Slot S level len z → Fin 3
  | .inl _ => 0
  | .inr _ => 1

theorem axis_ne_vertical {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {z : ℤ}
    (t : Slot S level len z) : axis t ≠ 2 := by
  cases t
  · exact (by decide : (0 : Fin 3) ≠ 2)
  · exact (by decide : (1 : Fin 3) ≠ 2)

theorem endings_starts_disjoint (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) :
    Disjoint (endings S level len z) (starts S level len z) := by
  apply Finset.disjoint_left.mpr
  intro t hEnd hStart
  have he := (Finset.mem_filter.mp hEnd).2
  have hs := (Finset.mem_filter.mp hStart).2
  omega

theorem port_injective {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {z : ℤ} :
    Function.Injective (port : Slot S level len z → ι) := by
  intro t s h
  have hDisj := Finset.disjoint_left.mp (endings_starts_disjoint S level len z)
  rcases t with t | t <;> rcases s with s | s
  · exact congrArg Sum.inl (Subtype.ext h)
  · change t.val = s.val at h
    exact (hDisj t.property (h.symm ▸ s.property)).elim
  · change t.val = s.val at h
    exact (hDisj s.property (h ▸ t.property)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- The signed charge hypothesis used by the positive physical cohort
compiler is a consequence of literal zero charge of the original region.
Reindexing supports repeated footprints as cells, while the distinct
endpoint slots themselves are preserved. -/
theorem signed_input_eq_zero_of_physical_event {P : Finset (Box 4)} (i : Fin 4)
    (start cut : ℤ) (height : ℕ) (ambient : Finset (Site 3))
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (F : ι → HalfOpenLatticeBox 3)
    (hDisj : (S : Set ι).PairwiseDisjoint (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells))
    (hFit : S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells) ⊆
      extrudedRegion i start height ambient)
    (hZero : finiteRegionCharge P (extrudedRegion i start height ambient \
      S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells)) = 0)
    (hCut : start < cut ∧ cut < start + (height : ℤ))
    {n : ℕ} (e : Fin n ≃ Slot S level len cut) :
    (∑ t : Fin n, if axis (e t) = 0
      then finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) (F (port (e t))).finsetCells
      else -finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) (F (port (e t))).finsetCells) = 0 := by
  classical
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  let charge (t : ι) := finiteRegionCharge Q (F t).finsetCells
  let signed (t : Slot S level len cut) := if axis t = 0 then charge (port t) else -charge (port t)
  have hBalance := projectedPorts_event_charge_balance P i start cut height ambient S level len
    (fun t => (F t).finsetCells) hDisj hFit hZero hCut
  change (∑ t : Fin n, signed (e t)) = 0
  rw [Fintype.sum_bijective e e.bijective _ signed (fun _ => rfl), Fintype.sum_sum_type]
  have hE : (∑ t : ↥(endings S level len cut), signed (.inl t)) = ∑ t ∈ endings S level len cut, charge t := by
    change (∑ t ∈ (endings S level len cut).attach, charge t.val) = _
    exact Finset.sum_attach (endings S level len cut) charge
  have hS : (∑ t : ↥(starts S level len cut), signed (.inr t)) = ∑ t ∈ starts S level len cut, -charge t := by
    change (∑ t ∈ (starts S level len cut).attach, -charge t.val) = _
    exact Finset.sum_attach (starts S level len cut) (fun t => -charge t)
  rw [hE, hS, Finset.sum_neg_distrib]
  change (∑ t ∈ endings S level len cut, charge t) = ∑ t ∈ starts S level len cut, charge t at hBalance
  rw [hBalance, add_neg_cancel]

end PhysicalEndpointCohort

end ContinuousRectangleTilings
