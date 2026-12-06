import Theorems.RectangleTilingsShoulderedActualTwoSidedCohort
import Theorems.RectangleTilingsCapCollarPrimitives
import Theorems.RectangleTilingsFixedWindowExportSelectors
import Theorems.RectangleTilingsIndependentFarOutletSplit

/-! Literal upper primitives from the actual shouldered cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.isNestedIn_paletteHalo {d : ℕ} (R : HalfOpenLatticeBox d)
    (W : ℕ) (hR : ∀ j, R.lower j ≤ R.upper j) : R.IsNestedIn (paletteHalo R W) := by
  intro j
  have h := Int.natCast_nonneg W
  exact ⟨by change R.lower j - (W : ℤ) ≤ R.lower j; omega,
    hR j, by change R.upper j ≤ R.upper j + (W : ℤ); omega⟩

theorem HalfOpenLatticeBox.separatedBy_of_disjoint_paletteHalo {d : ℕ} {A R : HalfOpenLatticeBox d}
    (hA : ∀ j, A.lower j < A.upper j) (hR : ∀ j, R.lower j < R.upper j) {W : ℕ}
    (h : Disjoint A.finsetCells (paletteHalo R W).finsetCells) : A.SeparatedBy R (W : ℤ) := by
  have h0 := Int.natCast_nonneg W
  have hHalo (j : Fin d) : (paletteHalo R W).lower j < (paletteHalo R W).upper j := by
    change R.lower j - (W : ℤ) < R.upper j + (W : ℤ)
    have := hR j
    omega
  obtain ⟨j, h | h⟩ := HalfOpenLatticeBox.separatedBy_zero_of_disjoint hA hHalo
    (Set.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp h
      ((A.mem_finsetCells_iff x).mpr hx) (((paletteHalo R W).mem_finsetCells_iff x).mpr hy))
  · change A.upper j + 0 ≤ R.lower j - (W : ℤ) at h
    exact ⟨j, Or.inl (by omega)⟩
  · change R.upper j + (W : ℤ) + 0 ≤ A.lower j at h
    exact ⟨j, Or.inr (by omega)⟩

namespace ProjectedArray.PhysicalCohortArrayPattern

def weakenGap {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {input : Finset (Site 3)}
    {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound)
    {requested : ℕ} (hGap : requested ≤ gap) : PhysicalCohortArrayPattern P M movie input O scale requested front bound where
  count := A.count
  count_le := A.count_le
  array := A.array
  height := A.height
  clearance p j := by
    have h := A.clearance p j
    have h' := Int.ofNat_le.mpr hGap
    exact ⟨by omega, by omega⟩
  separated p q h := (A.separated p q h).lower_gap (Int.ofNat_le.mpr hGap)
  positive := A.positive
  periodCharge := A.periodCharge

end ProjectedArray.PhysicalCohortArrayPattern

structure ShoulderedUpperPrimitives (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (A : HalfOpenLatticeBox 3) (start : ℤ) (height reserve bound : ℕ)
    (radius space : ℤ) (arena : Finset (Site 3))
    {τ : Type} [Fintype τ] (atom : τ → HalfOpenLatticeBox 3) where
  count : ℕ
  count_le : count ≤ bound
  box : Fin count → HalfOpenLatticeBox 3
  normal : Fin count → Fin 3
  baseline : Fin count → Site 3
  ambient : ∀ p, (box p).IsNestedIn A
  normal_pos : ∀ p, (box p).lower (normal p) < (box p).upper (normal p)
  periodic : ∀ p, (M : ℤ) ∣ (box p).upper (normal p) - (box p).lower (normal p)
  baselines : ∀ p j, j ≠ normal p → (box p).lower j + radius ≤ baseline p j ∧
    baseline p j + radius < (box p).upper j ∧ (M : ℤ) ∣ baseline p j - (box p).lower j
  wall : ∀ p, (box p).NormalWallMargins A (normal p) reserve ∧
    ((reserve : ℤ) ≤ (box p).lower (normal p) - A.lower (normal p) ∨
      (reserve : ℤ) ≤ A.upper (normal p) - (box p).upper (normal p)) ∧
    (box p).NormalContactWidth A (normal p) reserve
  clear : ∀ p q (B : HalfOpenLatticeBox 3), B.IsNestedIn (box p) →
    (∀ j, B.lower j < B.upper j) →
    (∀ j ≠ normal p, baseline p j ≤ B.lower j ∧ B.upper j ≤ baseline p j + radius) →
    B.SeparatedBy (atom q) space
  direct : Finset (Site 3)
  positive : FiniteRegionTiling P (extrudedRegion movie start height direct)
  disjoint : Pairwise fun p q => Disjoint (box p).finsetCells (box q).finsetCells
  cover : (Finset.univ.biUnion fun p => (box p).finsetCells) ∪ direct =
      arena \ Finset.univ.biUnion (fun q => (atom q).finsetCells)
  directDisjoint : Disjoint (Finset.univ.biUnion fun p => (box p).finsetCells) direct

theorem TwoAxisCondition.exists_shoulderedUpperPrimitives_splitMargins_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (radius : ℤ) (hRadius : 0 < radius) :
    ∃ cutoff : ℕ, ∀ {τ : Type} [Fintype τ] (A : HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height reserve far bound transverse W : ℕ)
      (space : ℤ) (arena : Finset (Site 3)) (atom : τ → HalfOpenLatticeBox 3),
    let upper (q : τ) := paletteHalo (atom q) W
    let holes := Finset.univ.biUnion (fun q => (upper q).finsetCells)
    ∀ H : AuxiliaryBasePrimitiveCover M transverse bound (arena \ holes),
    arena ⊆ A.finsetCells →
    (∀ q, (upper q).finsetCells ⊆ arena) →
    (∀ q j, A.lower j + (reserve : ℤ) ≤ (upper q).lower j ∧
      (upper q).upper j + (reserve : ℤ) ≤ A.upper j) →
    (Pairwise fun p q => Disjoint (upper p).finsetCells (upper q).finsetCells) →
    (∀ q j, (cutoff : ℤ) ≤ (atom q).upper j - (atom q).lower j) →
    (∀ q j, 2 * radius + (M : ℤ) < (atom q).upper j - (atom q).lower j) →
    0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
    (M : ℕ) ∣ W → cutoff ≤ height → 0 < transverse →
    2 * radius + (M : ℤ) + 1 ≤ transverse → 0 < reserve →
    reserve ≤ far →
    (∀ j, 2 * (far : ℤ) + 2 * ((max reserve far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j) →
    (∀ q j, (far : ℤ) ≤ (upper q).lower j - A.lower j ∨ (far : ℤ) ≤ A.upper j - (upper q).upper j) →
    (∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
      (H.box p).NormalContactWidth A (H.normal p) reserve) →
    ∃ D : ShoulderedUpperPrimitives P M movie A start height reserve
        (2 * bound + 6 * Fintype.card τ) radius space arena atom,
      ∀ p : Fin D.count, let j := D.normal p
      (far : ℤ) ≤ (D.box p).lower j - A.lower j ∨ (far : ℤ) ≤ A.upper j - (D.box p).upper j := by
  classical
  obtain ⟨cutoff, build⟩ := hP.exists_capCollarPrimitives_four M hM radius hRadius.le
  refine ⟨cutoff, ?_⟩
  intro τ _ A movie start height reserve far bound transverse W space arena atom upper holes H
    hArena hUpper hInset hPair hCutoff hWidth hSpace hWide hWMin hWM hTime hTrans hOffset hReserve hFarFloor hRoom hFarUpper hWalls
  have hSpaceW : space ≤ (W : ℤ) := by
    have := Int.natCast_nonneg (M : ℕ)
    omega
  have hAtomPos (q : τ) (j : Fin 3) : (atom q).lower j < (atom q).upper j := by
    have h := hWidth q j
    have := Int.natCast_nonneg (M : ℕ)
    omega
  have hAtomNest (q : τ) : (atom q).IsNestedIn (upper q) :=
    (atom q).isNestedIn_paletteHalo W (fun j => (hAtomPos q j).le)
  have hWPos : (0 : ℤ) < (W : ℤ) := by
    have := Int.natCast_nonneg (M : ℕ)
    omega
  let C (q : τ) := Classical.choice (build (upper q) (atom q) W space movie start height (hAtomNest q)
    (hCutoff q) (hWidth q)
    (fun j b => Or.inr (by
      cases b <;> simp [annularGridInterval, upper, paletteHalo]))
    (fun j => ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [annularGridInterval, upper, paletteHalo] using
        (lt_add_of_pos_right ((atom q).upper j) hWPos)⟩⟩)
    hSpace hWide hWMin (Int.natCast_dvd_natCast.mpr hWM) hTime)
  obtain ⟨D, origin, hOrigin, hWall, hFar, hContact⟩ :=
    H.exists_wallSplit_with_contactWidth_splitMargins A M.pos hTrans hReserve (hReserve.trans_le hFarFloor)
      (Finset.sdiff_subset.trans hArena) hRoom (fun p => (hWalls p).1) (fun p => (hWalls p).2)
  let K := Fin D.count ⊕ Σ q : τ, Fin (C q).count
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let B : K → HalfOpenLatticeBox 3 := Sum.elim D.box (fun p => (C p.1).box p.2)
  let n : K → Fin 3 := Sum.elim D.normal (fun p => (C p.1).normal p.2)
  let offset := roundUpMultiple (M : ℕ) radius
  have hRound := roundUpMultiple_spec M.pos radius
  change (M : ℤ) ∣ offset ∧ radius ≤ offset ∧ offset < radius + (M : ℤ) at hRound
  let baseline : K → Site 3 := Sum.elim (fun p j => (D.box p).lower j + offset)
    (fun p => (C p.1).baseline p.2)
  let directs (q : τ) := (C q).direct
  let direct := Finset.univ.biUnion directs
  have hCount : Fintype.card K ≤ 2 * bound + 6 * Fintype.card τ := by
    have hTail : Fintype.card (Σ q : τ, Fin (C q).count) ≤ 6 * Fintype.card τ := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Nat.mul_comm 6]
      simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset τ)) (fun q _ => (C q).count_le)
    simpa only [K, Fintype.card_sum, Fintype.card_fin] using Nat.add_le_add D.count_le hTail
  have hCollarSub (q : τ) (p : Fin (C q).count) :
      ((C q).box p).finsetCells ⊆ (upper q).finsetCells \ (atom q).finsetCells := by
    intro u hu
    rw [← (C q).cover]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
  have hDirectSub (q : τ) : directs q ⊆ (upper q).finsetCells \ (atom q).finsetCells := by
    rw [← (C q).cover]
    exact Finset.subset_union_right
  have hHoles (q : τ) : (upper q).finsetCells ⊆ holes :=
    fun u hu => Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hu⟩
  have hOutside (p : Fin D.count) (q : τ) : Disjoint (D.box p).finsetCells (upper q).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp (D.box_subset p hu)).2 (hHoles q hv)
  have hDis : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    rintro (p | ⟨p, u⟩) (q | ⟨q, v⟩) hn
    · exact D.disjoint (fun h => hn (congrArg Sum.inl h))
    · exact (hOutside p q).mono_right ((hCollarSub q v).trans Finset.sdiff_subset)
    · exact (hOutside q p).symm.mono_left ((hCollarSub p u).trans Finset.sdiff_subset)
    · by_cases h : p = q
      · subst q
        exact (C p).disjoint (fun he => hn (congrArg Sum.inr (congrArg (Sigma.mk p) he)))
      · exact (hPair h).mono ((hCollarSub p u).trans Finset.sdiff_subset) ((hCollarSub q v).trans Finset.sdiff_subset)
  have hBase (p : K) (j : Fin 3) (hj : j ≠ n p) :
      (B p).lower j + radius ≤ baseline p j ∧ baseline p j + radius < (B p).upper j ∧
      (M : ℤ) ∣ baseline p j - (B p).lower j := by
    cases p with
    | inl p =>
      have h := (D.geometry p).transverseFat j hj
      change (D.box p).lower j + radius ≤ (D.box p).lower j + offset ∧
        (D.box p).lower j + offset + radius < (D.box p).upper j ∧
        (M : ℤ) ∣ (D.box p).lower j + offset - (D.box p).lower j
      rw [add_sub_cancel_left]
      exact ⟨by omega, by omega, hRound.1⟩
    | inr p => exact (C p.1).baselines p.2 j hj
  have hNormal (p : K) : (B p).lower (n p) < (B p).upper (n p) := by
    cases p with
    | inl p => exact (D.geometry p).supportPositive
    | inr p => exact (C p.1).normal_pos p.2
  have hPeriod (p : K) : (M : ℤ) ∣ (B p).upper (n p) - (B p).lower (n p) := by
    cases p with
    | inl p => exact (D.geometry p).supportPeriod
    | inr p => exact (C p.1).periodic p.2
  have hPos (p : K) (j : Fin 3) : (B p).lower j < (B p).upper j := by
    by_cases h : j = n p
    · subst j
      exact hNormal p
    · have h := hBase p j h
      omega
  have hBArena (p : K) : (B p).finsetCells ⊆ arena := by
    cases p with
    | inl p => exact (D.box_subset p).trans Finset.sdiff_subset
    | inr p => exact ((hCollarSub p.1 p.2).trans Finset.sdiff_subset).trans (hUpper p.1)
  have hNested (p : K) : (B p).IsNestedIn A :=
    HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hPos p) ((hBArena p).trans hArena)
  have hProtected (p : K) : (B p).NormalWallMargins A (n p) reserve ∧
      ((reserve : ℤ) ≤ (B p).lower (n p) - A.lower (n p) ∨
        (reserve : ℤ) ≤ A.upper (n p) - (B p).upper (n p)) ∧
      (B p).NormalContactWidth A (n p) reserve := by
    cases p with
    | inl p =>
      have h := Int.ofNat_le.mpr hFarFloor
      exact ⟨hWall p, (hFar p).imp (h.trans ·) (h.trans ·), hContact p⟩
    | inr p =>
      let k : K := .inr p
      let j := n k
      have h := hInset p.1 j
      have hn := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPos k)
        ((hCollarSub p.1 p.2).trans Finset.sdiff_subset) j
      change (B k).NormalWallMargins A j reserve ∧
        ((reserve : ℤ) ≤ (B k).lower j - A.lower j ∨ (reserve : ℤ) ≤ A.upper j - (B k).upper j) ∧
        (B k).NormalContactWidth A j reserve
      have hl : (reserve : ℤ) ≤ (B k).lower j - A.lower j := by omega
      have hu : (reserve : ℤ) ≤ A.upper j - (B k).upper j := by omega
      exact ⟨⟨Or.inr hl, Or.inr hu⟩, Or.inl hl, fun hc => by
        have hr := Int.natCast_pos.mpr hReserve
        change (B k).lower j = A.lower j ∨ (B k).upper j = A.upper j at hc
        rcases hc with h | h <;> omega⟩
  have hStrong (p : K) : (far : ℤ) ≤ (B p).lower (n p) - A.lower (n p) ∨
      (far : ℤ) ≤ A.upper (n p) - (B p).upper (n p) := by
    cases p with
    | inl p => exact hFar p
    | inr p =>
      let k : K := .inr p
      let j := n k
      have hn := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPos k)
        ((hCollarSub p.1 p.2).trans Finset.sdiff_subset) j
      change (far : ℤ) ≤ (B k).lower j - A.lower j ∨ (far : ℤ) ≤ A.upper j - (B k).upper j
      rcases hFarUpper p.1 j with hl | hu
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  have hClear (p : K) (q : τ) (Q : HalfOpenLatticeBox 3) (hQ : Q.IsNestedIn (B p))
      (hQp : ∀ j, Q.lower j < Q.upper j)
      (hQbase : ∀ j ≠ n p, baseline p j ≤ Q.lower j ∧ Q.upper j ≤ baseline p j + radius) :
      Q.SeparatedBy (atom q) space := by
    cases p with
    | inl p =>
      exact (HalfOpenLatticeBox.separatedBy_of_disjoint_paletteHalo hQp (hAtomPos q)
        ((hOutside p q).mono_left hQ.finsetCells_subset)).lower_gap hSpaceW
    | inr p =>
      by_cases he : p.1 = q
      · subst q
        exact (C p.1).clear p.2 Q hQbase
      · exact (HalfOpenLatticeBox.separatedBy_of_disjoint_paletteHalo hQp (hAtomPos q)
          ((hPair he).mono_left (hQ.finsetCells_subset.trans ((hCollarSub p.1 p.2).trans Finset.sdiff_subset)))).lower_gap hSpaceW
  have hPositive : FiniteRegionTiling P (extrudedRegion movie start height direct) := by
    change FiniteRegionTiling P (extrudedRegion movie start height (Finset.univ.biUnion directs))
    rw [extrudedRegion_biUnion]
    exact FiniteRegionTiling.biUnion _ _ (fun p _ q _ h => extrudedRegion_disjoint _ _ _
      ((hPair h).mono ((hDirectSub p).trans Finset.sdiff_subset) ((hDirectSub q).trans Finset.sdiff_subset))) (fun p _ => (C p).positive)
  let boxes := Finset.univ.biUnion fun p : Fin (Fintype.card K) => (B (e p)).finsetCells
  have hIndex (u : Site 3) : u ∈ boxes ↔ ∃ p : K, u ∈ (B p).finsetCells := by
    simp only [boxes, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, h⟩ => ⟨e p, h⟩, fun ⟨p, h⟩ => ⟨e.symm p, by simpa only [e.apply_symm_apply]⟩⟩
  have hClearDirect : Disjoint boxes direct := by
    apply Finset.disjoint_left.mpr
    intro u hb hd
    obtain ⟨p, hp⟩ := (hIndex u).mp hb
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hd
    cases p with
    | inl p => exact Finset.disjoint_left.mp (hOutside p q) hp (Finset.mem_sdiff.mp (hDirectSub q hq)).1
    | inr p =>
      by_cases he : p.1 = q
      · subst q
        exact Finset.disjoint_left.mp (C p.1).directDisjoint
          (Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hp⟩) hq
      · exact Finset.disjoint_left.mp (hPair he) (Finset.mem_sdiff.mp (hCollarSub p.1 p.2 hp)).1
          (Finset.mem_sdiff.mp (hDirectSub q hq)).1
  have hCover : boxes ∪ direct = arena \ Finset.univ.biUnion (fun q => (atom q).finsetCells) := by
    ext u
    simp only [direct, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [hIndex u]
    constructor
    · rintro (⟨p, hp⟩ | ⟨q, hq⟩)
      · refine ⟨hBArena p hp, ?_⟩
        rintro ⟨q, hq⟩
        have ho := (hAtomNest q).finsetCells_subset hq
        cases p with
        | inl p => exact Finset.disjoint_left.mp (hOutside p q) hp ho
        | inr p =>
          by_cases he : p.1 = q
          · subst q
            exact (Finset.mem_sdiff.mp (hCollarSub p.1 p.2 hp)).2 hq
          · exact Finset.disjoint_left.mp (hPair he) (Finset.mem_sdiff.mp (hCollarSub p.1 p.2 hp)).1 ho
      · have hd := Finset.mem_sdiff.mp (hDirectSub q hq)
        exact ⟨hUpper q hd.1, fun ⟨p, hp⟩ => by
          by_cases h : q = p
          · subst p
            exact hd.2 hp
          · exact Finset.disjoint_left.mp (hPair h) hd.1 ((hAtomNest p).finsetCells_subset hp)⟩
    · rintro ⟨hu, hn⟩
      by_cases h : u ∈ holes
      · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp h
        have hAnn : u ∈ (upper q).finsetCells \ (atom q).finsetCells :=
          Finset.mem_sdiff.mpr ⟨hq, fun h => hn ⟨q, h⟩⟩
        rw [← (C q).cover] at hAnn
        rcases Finset.mem_union.mp hAnn with hPrim | hDirect
        · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hPrim
          exact Or.inl ⟨.inr ⟨q, p⟩, hp⟩
        · exact Or.inr ⟨q, hDirect⟩
      · have hd : u ∈ arena \ holes := Finset.mem_sdiff.mpr ⟨hu, h⟩
        rw [← D.cover] at hd
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hd
        exact Or.inl ⟨.inl p, hp⟩
  exact ⟨{
    count := Fintype.card K
    count_le := hCount
    box := B ∘ e
    normal := n ∘ e
    baseline := baseline ∘ e
    ambient := fun p => hNested (e p)
    normal_pos := fun p => hNormal (e p)
    periodic := fun p => hPeriod (e p)
    baselines := fun p => hBase (e p)
    wall := fun p => hProtected (e p)
    clear := fun p => hClear (e p)
    direct := direct
    positive := hPositive
    disjoint := fun _ _ h => hDis (fun h' => h (e.injective h'))
    cover := hCover
    directDisjoint := hClearDirect }, fun p => hStrong (e p)⟩

theorem TwoAxisCondition.exists_shoulderedUpperPrimitives_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (radius : ℤ) (hRadius : 0 < radius) :
    ∃ cutoff : ℕ, ∀ {τ : Type} [Fintype τ] (A : HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height reserve bound transverse W : ℕ)
      (space : ℤ) (arena : Finset (Site 3)) (atom : τ → HalfOpenLatticeBox 3),
    let upper (q : τ) := paletteHalo (atom q) W
    let holes := Finset.univ.biUnion (fun q => (upper q).finsetCells)
    ∀ H : AuxiliaryBasePrimitiveCover M transverse bound (arena \ holes),
    arena ⊆ A.finsetCells →
    (∀ q, (upper q).finsetCells ⊆ arena) →
    (∀ q j, A.lower j + (reserve : ℤ) ≤ (upper q).lower j ∧
      (upper q).upper j + (reserve : ℤ) ≤ A.upper j) →
    (Pairwise fun p q => Disjoint (upper p).finsetCells (upper q).finsetCells) →
    (∀ q j, (cutoff : ℤ) ≤ (atom q).upper j - (atom q).lower j) →
    (∀ q j, 2 * radius + (M : ℤ) < (atom q).upper j - (atom q).lower j) →
    0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
    (M : ℕ) ∣ W → cutoff ≤ height → 0 < transverse →
    2 * radius + (M : ℤ) + 1 ≤ transverse → 0 < reserve →
    (∀ j, 4 * (reserve : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
      (H.box p).NormalContactWidth A (H.normal p) reserve) →
    Nonempty (ShoulderedUpperPrimitives P M movie A start height reserve
      (2 * bound + 6 * Fintype.card τ) radius space arena atom) := by
  obtain ⟨cutoff, build⟩ := hP.exists_shoulderedUpperPrimitives_splitMargins_four M hM radius hRadius
  refine ⟨cutoff, ?_⟩
  intro τ _ A movie start height reserve bound transverse W space arena atom upper holes H
    hArena hUpper hInset hPair hCutoff hWidth hSpace hWide hWMin hWM hTime hTrans hOffset hReserve hRoom hWalls
  have hRoom' (j : Fin 3) : 2 * (reserve : ℤ) + 2 * ((max reserve reserve : ℕ) : ℤ) + (M : ℤ) ≤
      A.upper j - A.lower j := by
    rw [max_self]
    have h := hRoom j
    omega
  have hFar (q : τ) (j : Fin 3) :
      (reserve : ℤ) ≤ (upper q).lower j - A.lower j ∨ (reserve : ℤ) ≤ A.upper j - (upper q).upper j :=
    Or.inl (by have h := (hInset q j).1; omega)
  obtain ⟨actual, _⟩ := build A movie start height reserve reserve bound transverse W space arena atom H hArena
    hUpper hInset hPair hCutoff hWidth hSpace hWide hWMin hWM hTime hTrans hOffset hReserve le_rfl hRoom' hFar hWalls
  exact ⟨actual⟩

end ContinuousRectangleTilings
