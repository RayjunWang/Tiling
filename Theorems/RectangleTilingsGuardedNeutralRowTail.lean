import Theorems.RectangleTilingsGuardedStationaryColumnExports
import Theorems.RectangleTilingsUniformOuterCapCover
import Theorems.RectangleTilingsPositiveFootprintPlacement
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! Build a guarded tail from a neutral prescribed row. Its source width
and time floor precede the late distance to every live array column. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_guardedNeutralRowTail_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minSide minHeight : ℕ, 0 < minSide ∧ 0 < minHeight ∧
    ∀ countBound bound space : ℕ, ∃ gap room portBound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (F : ι → HalfOpenLatticeBox 3)
      (start : ℤ) (height : ℕ), I.card ≤ countBound → minHeight ≤ height →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (F p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minSide : ℤ) ≤ (F p).upper j - (F p).lower j ∧
        (F p).upper j - (F p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (F p).lower j ∧ (F p).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (gap : ℤ)) →
      let free := B.finsetCells \ I.biUnion (fun p => (F p).finsetCells)
      finiteRegionCharge (periodPalette M) free = 0 →
      ∃ U : Finset (Site 4), ∃ S : LiteralMoviePorts M movie (start + (height : ℤ))
        (C + (M : ℕ)) portBound true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (F q) (space : ℤ)) ∧
        U ⊆ extrudedRegion movie start height free ∧
        FiniteRegionTiling P (extrudedRegion movie start height free \ U) := by
  classical
  obtain ⟨C, hC, hFloor, ports⟩ := hP.exists_guardedStationaryColumnExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨ht, width, radius, hRadius, ports⟩ := ports guard hGuard
  obtain ⟨minSide, hMin, collars⟩ := hP.exists_mixedCapCollars_four M hM movie radius hRadius.le 1
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M width
  obtain ⟨oldMin, _, core⟩ := exists_uniform_outerCapAuxiliaryCover M c d hcd width hc hd
  let minHeight := max (max ht minSide) 1
  refine ⟨minSide, minHeight, hMin, (Nat.zero_lt_succ 0).trans_le (le_max_right _ _), ?_⟩
  intro n bound space
  let need := max (max minSide oldMin) (space + (2 * radius + (M : ℤ)).toNat + 2)
  let W := need * (M : ℕ)
  have hNeed : need ≤ W := Nat.le_mul_of_pos_right need M.pos
  have hWMin : minSide ≤ W := (le_max_left _ _).trans ((le_max_left _ _).trans hNeed)
  have hWOld : oldMin ≤ W := (le_max_right _ _).trans ((le_max_left _ _).trans hNeed)
  have hWOne : 1 ≤ W := hMin.trans_le hWMin
  have hWide : (space : ℤ) + 2 * radius + (M : ℤ) < (W : ℤ) := by
    have h := Int.ofNat_le.mpr ((le_max_right (max minSide oldMin) _).trans hNeed)
    have he : 0 ≤ 2 * radius + (M : ℤ) := by positivity
    rw [Nat.cast_add, Nat.cast_add, Int.toNat_of_nonneg he] at h
    omega
  let reach := W + 4 * oldMin
  obtain ⟨fat, margin, boundOut, _, fill⟩ := core n (bound + 2 * reach)
  let gap := max margin (6 * oldMin + 1) + 2 * reach
  let room := max fat (bound + 2 * reach + 1)
  refine ⟨gap, room, boundOut + 6 * n, ?_⟩
  intro ι I B F start height hCount hHeight hRoom hNested hFWidth hRim hSep free hZero
  let J : Finset Empty := ∅
  let absent (p : Empty) : HalfOpenLatticeBox 3 := p.elim
  let noNormal (p : Empty) : Fin 3 := p.elim
  let raw := Sum.elim F absent
  have hFContact (p : ι) (hp : p ∈ I) (j : Fin 3) :
      ((F p).lower j = B.lower j ∨ ((W + max (4 * oldMin) 1 : ℕ) : ℤ) ≤ (F p).lower j - B.lower j) ∧
      ((F p).upper j = B.upper j ∨ ((W + max (4 * oldMin) 1 : ℕ) : ℤ) ≤ B.upper j - (F p).upper j) := by
    have hw := hRim p hp j
    have hWR : W ≤ reach := Nat.le_add_right _ _
    have hPR : max (4 * oldMin) 1 ≤ reach := max_le (Nat.le_add_left _ _) (hWOne.trans hWR)
    have hWRim : W + max (4 * oldMin) 1 ≤ gap :=
      (Nat.add_le_add hWR hPR).trans (by dsimp only [gap]; omega)
    have hz := Int.ofNat_le.mpr hWRim
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

  have hRawSep : (↑(I.disjSum J) : Set (ι ⊕ Empty)).Pairwise fun p q =>
      (raw p).SeparatedBy (raw q) (((6 * oldMin + 1) + 2 * reach : ℕ) : ℤ) := by
    rintro (p | p) hp (q | q) hq hn
    · have hp' := Finset.inl_mem_disjSum.mp hp
      have hq' := Finset.inl_mem_disjSum.mp hq
      have h := hSep hp' hq' (fun he => hn (congrArg Sum.inl he))
      exact h.lower_gap (Int.ofNat_le.mpr (Nat.add_le_add_right (le_max_right _ _) _))
    · exact q.elim
    · exact p.elim
    · exact p.elim
  have hBRoom (j : Fin 3) : ((bound + 2 * reach + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j := by
    exact (Int.ofNat_le.mpr (le_max_right fat (bound + 2 * reach + 1))).trans (hRoom j)
  obtain ⟨X, hGrow, _⟩ := collars I J B F absent noNormal start height W oldMin bound (space : ℤ)
    ((le_max_right ht minSide).trans ((le_max_left _ _).trans hHeight))
    (max_le hWMin (max_le hWOne hWOld)) (dvd_mul_left _ _) (Int.natCast_nonneg _) hWide
    hBRoom hNested hFWidth hFContact
    (fun p _ => p.elim) (fun p _ => p.elim) (fun p _ => p.elim) (fun p _ => p.elim)
    (fun p _ => p.elim) hRawSep
  let K := I.disjSum J
  have hK : K.card ≤ n := by simpa only [K, Finset.card_disjSum, J, Finset.card_empty, Nat.add_zero] using hCount
  have hRaw : K.biUnion (fun p => (raw p).finsetCells) = I.biUnion (fun p => (F p).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hu⟩
      cases p with
      | inl p => exact ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      | inr p => exact p.elim
    · rintro ⟨p, hp, hu⟩
      exact ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
  have hXSize (p : ι ⊕ Empty) (hp : p ∈ K) (j : Fin 3) :
      (oldMin : ℤ) ≤ (X.outer p).upper j - (X.outer p).lower j ∧
      (X.outer p).upper j - (X.outer p).lower j ≤ ((bound + 2 * reach : ℕ) : ℤ) := by
    cases p with
    | inr p => exact p.elim
    | inl p =>
      have h := hGrow (Sum.inl p) hp j
      have hF := (hFWidth p (Finset.inl_mem_disjSum.mp hp) j).2
      change ((F p).lower j - (X.outer (.inl p)).lower j ≤ (reach : ℤ) ∧
        (X.outer (.inl p)).upper j - (F p).upper j ≤ (reach : ℤ)) at h
      have hGeom := X.fat (Sum.inl p) hp j
      refine ⟨(Int.ofNat_le.mpr (le_max_right 1 oldMin)).trans hGeom, ?_⟩
      push_cast
      omega

  let work := B.finsetCells \ K.biUnion (fun p => (X.outer p).finsetCells)
  have hInsideCells (p : ι ⊕ Empty) (hp : p ∈ K) :
      (raw p).finsetCells ⊆ (X.outer p).finsetCells :=
    (X.inner p hp).finsetCells_subset
  have hOuterCells (p : ι ⊕ Empty) (hp : p ∈ K) :
      (X.outer p).finsetCells ⊆ B.finsetCells :=
    (X.nested p hp).finsetCells_subset
  have hOuterDis : (K : Set (ι ⊕ Empty)).PairwiseDisjoint (fun p => (X.outer p).finsetCells) := by
    intro p hp q hq hpq
    exact (X.separated hp hq hpq).disjoint_finsetCells (by
      first | exact Int.natCast_nonneg _ | positivity)
  have hShellZero (p : ι ⊕ Empty) (hp : p ∈ K) :
      finiteRegionCharge (periodPalette M) ((X.outer p).finsetCells \ (raw p).finsetCells) = 0 :=
    (X.collars ⟨p, hp⟩).charge
  have hOldZero : finiteRegionCharge (periodPalette M) (B.finsetCells \ K.biUnion (fun p => (raw p).finsetCells)) = 0 := by
    rw [hRaw]
    exact hZero
  have hCoreZero : finiteRegionCharge (periodPalette M) work = 0 :=
    cap_core_projected_zero_of_neutral_collars (periodPalette_twoAxisCondition M) M
      (periodPalette_side_dvd M) K B.finsetCells (fun p => (X.outer p).finsetCells) (fun p => (raw p).finsetCells)
      hInsideCells hOuterCells hOuterDis hShellZero hOldZero
  have hCoreAux : finiteRegionCharge (auxiliaryBarPalette M c d) work = 0 :=
    (auxiliaryBarPalette_zeroCharge_iff M c d hcd work).mpr hCoreZero

  have hFace (p : ι ⊕ Empty) (hp : p ∈ K) (j : Fin 3) :
      ((X.outer p).lower j = B.lower j ∨ (margin : ℤ) ≤ (X.outer p).lower j - B.lower j) ∧
      ((X.outer p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (X.outer p).upper j) := by
    cases p with
    | inr p => exact p.elim
    | inl p =>
      have h := hGrow (Sum.inl p) hp j
      have hF := hRim p (Finset.inl_mem_disjSum.mp hp) j
      change ((F p).lower j - (X.outer (.inl p)).lower j ≤ (reach : ℤ) ∧
        (X.outer (.inl p)).upper j - (F p).upper j ≤ (reach : ℤ)) at h
      have hGap : ((margin + reach : ℕ) : ℤ) ≤ (gap : ℤ) :=
        Int.ofNat_le.mpr (Nat.add_le_add (le_max_left _ _) (by omega : reach ≤ 2 * reach))
      push_cast at hGap
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  have hESep : (K : Set (ι ⊕ Empty)).Pairwise fun p q => (X.outer p).SeparatedBy (X.outer q) (margin : ℤ) := by
    rintro (p | p) hp (q | q) hq hn
    · have h := hSep (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
        (fun he => hn (congrArg Sum.inl he))
      have hg : (F p).SeparatedBy (F q) ((margin : ℤ) + (reach : ℤ) + (reach : ℤ)) :=
        h.lower_gap (by
          have hh := Int.ofNat_le.mpr (le_max_left margin (6 * oldMin + 1))
          dsimp only [gap]
          push_cast
          omega)
      exact hg.of_bounded_expansions
        (fun j => by simpa only [reach, raw, Sum.elim_inl] using hGrow (Sum.inl p) hp j)
        (fun j => by simpa only [reach, raw, Sum.elim_inl] using hGrow (Sum.inl q) hq j)
    · exact q.elim
    · exact p.elim
    · exact p.elim
  obtain ⟨cover⟩ := fill B K X.outer hK
    (fun j => (Int.ofNat_le.mpr (le_max_left fat _)).trans (hRoom j))
    X.nested hXSize hFace hESep hCoreAux
  obtain ⟨U, S, hWidths, hApart, hSafe, hSub, hPos⟩ := ports K B raw X.outer movie start height boundOut
    (space : ℤ) ((le_max_left ht minSide).trans ((le_max_left _ _).trans hHeight))
    X.inner X.nested (fun p hp j => sub_pos.mp ((Int.ofNat_lt.mpr
      ((Nat.zero_lt_succ 0).trans_le (le_max_left 1 oldMin))).trans_le (X.fat p hp j)))
    (fun _ hp _ hq hn => (X.separated hp hq hn).disjoint_finsetCells (by positivity)) X.outside cover X.collars
  let S' : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) (boundOut + 6 * n) true U :=
    { S with count_le := S.count_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hK) _) }
  refine ⟨U, S', hWidths, hApart, ?_, ?_, ?_⟩
  · intro p q hq
    exact hSafe p (Sum.inl q) (Finset.inl_mem_disjSum.mpr hq)
  · change U ⊆ extrudedRegion movie start height (B.finsetCells \ I.biUnion (fun p => (F p).finsetCells))
    rw [← hRaw]
    exact hSub
  · change FiniteRegionTiling P (extrudedRegion movie start height
      (B.finsetCells \ I.biUnion (fun p => (F p).finsetCells)) \ U)
    rw [← hRaw]
    exact hPos

theorem TwoAxisCondition.exists_guardedNeutralRowTail_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ C minSide minHeight : ℕ, 0 < C ∧ floor ≤ C ∧ 0 < minSide ∧ 0 < minHeight ∧
    ∀ countBound bound space : ℕ, ∃ gap room portBound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (F : ι → HalfOpenLatticeBox 3)
      (start : ℤ) (height : ℕ), I.card ≤ countBound → minHeight ≤ height →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (F p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minSide : ℤ) ≤ (F p).upper j - (F p).lower j ∧
        (F p).upper j - (F p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (F p).lower j ∧ (F p).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (gap : ℤ)) →
      let free := B.finsetCells \ I.biUnion (fun p => (F p).finsetCells)
      finiteRegionCharge (periodPalette M) free = 0 →
      ∃ U : Finset (Site 4), ∃ S : LiteralMoviePorts M movie (start + (height : ℤ))
        (C + (M : ℕ)) portBound true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (F q) (space : ℤ)) ∧
        U ⊆ extrudedRegion movie start height free ∧
        FiniteRegionTiling P (extrudedRegion movie start height free \ U) := by
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_guardedNeutralRowTail_widthFirst_four M hM movie floor
  obtain ⟨minSide, minHeight, hSide, hHeight, build⟩ := build guard hGuard
  exact ⟨C, minSide, minHeight, hC, hFloor, hSide, hHeight, build⟩

end ContinuousRectangleTilings
