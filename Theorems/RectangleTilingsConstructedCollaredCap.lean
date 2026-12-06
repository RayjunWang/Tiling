import Theorems.RectangleTilingsConstructedOuterCap
import Theorems.RectangleTilingsColumnCollarPlacement
import Theorems.RectangleTilingsCapCollarAssembly

/-! Build an inward-facing cap around the actual stationary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar

private theorem projected_box_subset_of_extruded {D : HalfOpenLatticeBox 4} (movie : Fin 4)
    (start : ℤ) (height : ℕ) (U : Finset (Site 3)) (hD : D.lower movie < D.upper movie)
    (hSub : D.finsetCells ⊆ extrudedRegion movie start height U) :
    (projectedLatticeBox D movie).finsetCells ⊆ U := by
  intro v hv
  let u := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie (D.lower movie) v
  have hu : u ∈ D.finsetCells := by
    apply (D.mem_finsetCells_iff _).mpr
    intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      simpa only [u, Fin.insertNth_apply_same] using And.intro (le_refl (D.lower movie)) hD
    · simpa only [projectedLatticeBox, u, Fin.removeNth, Fin.insertNth_apply_succAbove] using
        ((projectedLatticeBox D movie).mem_finsetCells_iff _).mp hv k
  simpa only [u, Fin.removeNth_insertNth] using ((mem_extrudedRegion _ _ _ _ _).mp (hSub hu)).2.2

def ConstructedCollaredOuterCapAtScale (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (minimum capHeight scale : ℕ) : Prop :=
      ∀ S countBound oldBound : ℕ, ∃ clearance room arrayBound channelBound : ℕ,
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι) (F : ι → HalfOpenLatticeBox 3),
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
      ∃ (k r : ℕ) (a : Fin k → Atom P) (ports : Fin r → HalfOpenLatticeBox 4),
        let full := extrudedRegion movie start height V
        let incoming := arrayInputPrefix Finset.univ movie scale start a
        let excluded := Finset.univ.biUnion (fun p => (ports p).finsetCells)
        k ≤ arrayBound ∧ r ≤ channelBound ∧ (∀ p, (a p).height = height) ∧
        Pairwise (fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
          (arrayFootprint movie (a q) scale).finsetCells) ∧
        (∀ p, (ports p).lower movie = start ∧ ∃ j, j ≠ movie ∧
          ((M : ℕ) : ℤ) ∣ (ports p).upper j - (ports p).lower j) ∧
        (∀ p j, (ports p).lower j < (ports p).upper j) ∧
        (∀ q p, p ∈ I → (projectedLatticeBox (ports q) movie).SeparatedBy (F p) (S : ℤ)) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint incoming excluded ∧ incoming ∪ excluded ⊆ full ∧
        FiniteRegionTiling P (full \ (incoming ∪ excluded))

theorem TwoAxisCondition.exists_constructedCollaredOuterCapAtScale_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ minimum capHeight scaleMin : ℕ, 0 < minimum ∧ 0 < capHeight ∧
      ∀ scale ≥ scaleMin, Nat.ModEq (M : ℕ) scale 1 → ConstructedCollaredOuterCapAtScale P M movie minimum capHeight scale := by
  classical
  obtain ⟨Q, qHeight, hQ, hQHeight, buildCore⟩ := hP.exists_constructedOuterCapAtScale_four M hM movie
  obtain ⟨C, hC, buildCollar⟩ := hP.exists_stationaryCollarLowerExports_four M hM
  let minimum := max Q C
  let capHeight := max qHeight C
  have hCQ : Q ≤ minimum := le_max_left _ _
  have hCC : C ≤ minimum := le_max_right _ _
  refine ⟨minimum, capHeight, Q, hQ.trans_le hCQ, hQHeight.trans_le (le_max_left _ _), ?_⟩
  intro scale hScale hPhase S countBound oldBound
  obtain ⟨W, hW, hWDvd, hSW, buildCollar⟩ := buildCollar S
  obtain ⟨margin, wCore, arrayBound, coreBound, buildCore⟩ :=
    buildCore scale hScale hPhase countBound (oldBound + 2 * W)
  let spacing := max margin S
  let clearance := 2 * W + spacing
  let room := wCore + oldBound + 1
  refine ⟨clearance, room, arrayBound, coreBound + 6 * countBound, ?_⟩
  intro ι B I F hCount hWide hNested hWidths hBoundary hSep V hCharge start height hHeight
  let E (p : ι) := ambientColumnCollar B (F p) W
  have hMargin : W ≤ clearance := by dsimp only [clearance]; omega
  have hSpaceMargin : (margin : ℤ) ≤ (spacing : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hSpaceS : (S : ℤ) ≤ (spacing : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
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
      (Q : ℤ) ≤ (E p).upper j - (E p).lower j ∧
      (E p).upper j - (E p).lower j ≤ ((oldBound + 2 * W : ℕ) : ℤ) := by
    obtain ⟨hl, hl', hu, hu'⟩ := hGrowth p hp j
    have h₁ := (Int.ofNat_le.mpr hCQ).trans (hWidths p hp j).1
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
  have hCCap (p : ↥I) := buildCollar (E p.val) (F p.val) movie start height
    ((le_max_right qHeight C).trans hHeight) (hSpec p.val p.property).1
    (fun j => (Int.ofNat_le.mpr hCC).trans (hWidths p.val p.property j).1)
    (hSpec p.val p.property).2.2.2.1 (hSpec p.val p.property).2.2.2.2
  choose collar hCollar using hCCap
  let shellPorts (p : ι) : Finset (Site 4) := if hp : p ∈ I then
    Finset.univ.biUnion (fun j => (collar ⟨p, hp⟩ j).finsetCells) else ∅
  have hRes (p : ↥I) : shellPorts p.val = Finset.univ.biUnion (fun j => (collar p j).finsetCells) :=
    dif_pos p.property
  have hInside (p : ι) (hp : p ∈ I) : (F p).finsetCells ⊆ (E p).finsetCells := (hSpec p hp).1.finsetCells_subset
  have hBase (p : ι) (hp : p ∈ I) : (E p).finsetCells ⊆ B.finsetCells := (hENested p hp).finsetCells_subset
  have hEd : (I : Set ι).PairwiseDisjoint (fun p => (E p).finsetCells) :=
    fun _ hp _ hq hn => (hESep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  let palette := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hPPer (R : Box 3) (hR : R ∈ palette) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (movie.succAbove j)
  have hNeutral : finiteRegionCharge palette (B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)) = 0 :=
    cap_core_projected_zero_of_neutral_collars (hP.deleteAxisPalette movie) M hPPer I B.finsetCells
      (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) hInside hBase hEd
      (fun p hp => (hCollar ⟨p, hp⟩).2.2.2.2.2) hCharge
  obtain ⟨k, r, a, capPorts, hK, hR, hType, hArrayDisj, hPOut, hCoreWidth, hPD, hAD, hSub, hTile⟩ :=
    buildCore B I E hCount (fun j => (Int.ofNat_le.mpr (show wCore ≤ room by dsimp only [room]; omega)).trans (hWide j))
      hENested hEWidth hWGap (fun _ hp _ hq hn => (hESep hp hq hn).lower_gap hSpaceMargin) hNeutral start height
      ((le_max_left qHeight C).trans hHeight)
  let incoming := arrayInputPrefix Finset.univ movie scale start a
  let capExcluded := Finset.univ.biUnion (fun p => (capPorts p).finsetCells)
  have hColSub (p : ι) (hp : p ∈ I) : shellPorts p ⊆
      extrudedRegion movie start height ((E p).finsetCells \ (F p).finsetCells) := by
    rw [hRes ⟨p, hp⟩]
    exact (hCollar ⟨p, hp⟩).2.2.2.1
  have hColTile (p : ι) (hp : p ∈ I) : FiniteRegionTiling P
      (extrudedRegion movie start height ((E p).finsetCells \ (F p).finsetCells) \ shellPorts p) := by
    rw [hRes ⟨p, hp⟩]
    exact (hCollar ⟨p, hp⟩).2.2.2.2.1
  obtain ⟨hCross, hCollarPair, hInsideAll, hAll⟩ := extruded_capCollars_assemble I B.finsetCells
    (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) hInside hBase hEd movie start height
    (incoming ∪ capExcluded) shellPorts hSub hTile hColSub hColTile
  let Slots := Σ p : ↥I, ↥(availableFaces (E p.val) (F p.val))
  let allPorts : Fin r ⊕ Slots → HalfOpenLatticeBox 4 := Sum.elim capPorts (fun s => collar s.1 s.2)
  let n := Fintype.card (Fin r ⊕ Slots)
  let label : Fin n ≃ Fin r ⊕ Slots := (Fintype.equivFin _).symm
  let final (p : Fin n) := allPorts (label p)
  have hSlotBound : Fintype.card Slots ≤ 6 * countBound := by
    change Fintype.card (Σ p : ↥I, ↥(availableFaces (E p.val) (F p.val))) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : ↥I, (6 : ℕ) := Finset.sum_le_sum (fun p _ => by
        rw [Fintype.card_coe]
        exact (hCollar p).1)
      _ = 6 * I.card := by simp [Nat.mul_comm]
      _ ≤ 6 * countBound := Nat.mul_le_mul_left _ hCount
  have hN : n ≤ coreBound + 6 * countBound := by
    dsimp only [n]
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hColMem (p : ↥I) (f : ↥(availableFaces (E p.val) (F p.val))) :
      (collar p f).finsetCells ⊆ shellPorts p.val := by
    rw [hRes p]
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, hu⟩
  have hCapMem (p : Fin r) : (capPorts p).finsetCells ⊆ capExcluded := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩
  have hShellWidth (s : Slots) (j : Fin 4) :
      (collar s.1 s.2).lower j < (collar s.1 s.2).upper j := by
    have h := (hCollar s.1).2.1 s.2
    by_cases he : j = movie.succAbove s.2.val.1
    · subst j
      have hh := h.2.2.1
      have hw : (0 : ℤ) < W := by exact_mod_cast hW
      change (collar s.1 s.2).upper (movie.succAbove s.2.val.1) -
        (collar s.1 s.2).lower (movie.succAbove s.2.val.1) = (W : ℤ) at hh
      omega
    · exact sub_pos.mp (h.2.2.2.2.1 j he).1
  have hAllWidth (q : Fin r ⊕ Slots) (j : Fin 4) :
      (allPorts q).lower j < (allPorts q).upper j := by
    cases q with
    | inl q => exact hCoreWidth q j
    | inr s => exact hShellWidth s j
  have hCoreProjection (q : Fin r) : (projectedLatticeBox (capPorts q) movie).finsetCells ⊆
      B.finsetCells \ I.biUnion (fun p => (E p).finsetCells) :=
    projected_box_subset_of_extruded movie start height _ (hCoreWidth q movie)
      ((hCapMem q).trans (Finset.subset_union_right.trans hSub))
  have hCoreClear (q : Fin r) (p : ι) (hp : p ∈ I) :
      (projectedLatticeBox (capPorts q) movie).SeparatedBy (F p) (S : ℤ) := by
    have hPos (j : Fin 3) : (projectedLatticeBox (capPorts q) movie).lower j <
        (projectedLatticeBox (capPorts q) movie).upper j := hCoreWidth q (movie.succAbove j)
    have hNest := HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset hPos ((hCoreProjection q).trans Finset.sdiff_subset)
    have hD : Disjoint (projectedLatticeBox (capPorts q) movie).cells (E p).cells := by
      apply Set.disjoint_left.mpr
      intro u h₁ h₂
      have hu := (hCoreProjection q) (((projectedLatticeBox (capPorts q) movie).mem_finsetCells_iff _).mpr h₁)
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨p, hp, ((E p).mem_finsetCells_iff _).mpr h₂⟩)
    apply (outsideColumnCollar_box_separated hNest hPos (fun j => ?_) hD).lower_gap (Int.ofNat_le.mpr hSW)
    have hh := (hWidths p hp j).1
    have hm : (0 : ℤ) < minimum := by exact_mod_cast hQ.trans_le hCQ
    omega
  have hShellClear (s : Slots) (p : ι) (hp : p ∈ I) :
      (projectedLatticeBox (collar s.1 s.2) movie).SeparatedBy (F p) (S : ℤ) := by
    by_cases he : s.1.val = p
    · subst p
      have hh := (hCollar s.1).2.1 s.2
      obtain ⟨j, hj⟩ := hh.2.2.2.2.2
      obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · subst j
        have hlo := hh.2.2.2.1
        have hpos := hShellWidth s movie
        have ht : 0 < height := hQHeight.trans_le ((le_max_left qHeight C).trans hHeight)
        simp only [extrudedBox_normal_upper, extrudedBox_normal_lower] at hj
        rcases hj with h | h <;> omega
      · refine ⟨k, ?_⟩
        simpa only [projectedLatticeBox, Fin.removeNth, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hj
    · have hD : (projectedLatticeBox (collar s.1 s.2) movie).finsetCells ⊆ (E s.1.val).finsetCells :=
        (projected_box_subset_of_extruded movie start height _ (hShellWidth s movie)
          ((hColMem s.1 s.2).trans (hColSub s.1.val s.1.property))).trans Finset.sdiff_subset
      have hPos (j : Fin 3) : (projectedLatticeBox (collar s.1 s.2) movie).lower j <
          (projectedLatticeBox (collar s.1 s.2) movie).upper j := hShellWidth s (movie.succAbove j)
      have hNested := HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset hPos hD
      have hh := (hESep s.1.property hp he).subbox_left hNested
      obtain ⟨j, hj⟩ := hh.lower_gap hSpaceS
      have hin := (hSpec p hp).1 j
      refine ⟨j, ?_⟩
      rcases hj with h | h
      · exact Or.inl (h.trans hin.1)
      · right
        have hOuter : (F p).upper j ≤ (E p).upper j := hin.2.2
        change (E p).upper j + (S : ℤ) ≤ (projectedLatticeBox (collar s.1 s.2) movie).lower j at h
        change (F p).upper j + (S : ℤ) ≤ (projectedLatticeBox (collar s.1 s.2) movie).lower j
        omega
  have hClearPort (q : Fin r ⊕ Slots) (p : ι) (hp : p ∈ I) :
      (projectedLatticeBox (allPorts q) movie).SeparatedBy (F p) (S : ℤ) := by
    cases q with
    | inl q => exact hCoreClear q p hp
    | inr s => exact hShellClear s p hp
  have hFinRead : Finset.univ.biUnion (fun p => (final p).finsetCells) = capExcluded ∪ I.biUnion shellPorts := by
    ext u
    constructor
    · intro hu
      obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
      change u ∈ (allPorts (label p)).finsetCells at hu
      cases he : label p with
      | inl q => rw [he] at hu; exact Finset.mem_union_left _ (hCapMem q hu)
      | inr s =>
        rw [he] at hu
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s.1.val, s.1.property, hColMem s.1 s.2 hu⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        refine Finset.mem_biUnion.mpr ⟨label.symm (Sum.inl p), Finset.mem_univ _, ?_⟩
        simpa only [final, Equiv.apply_symm_apply, allPorts, Sum.elim_inl] using hu
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        rw [hRes ⟨p, hp⟩] at hu
        obtain ⟨f, _, hu⟩ := Finset.mem_biUnion.mp hu
        refine Finset.mem_biUnion.mpr ⟨label.symm (Sum.inr ⟨⟨p, hp⟩, f⟩), Finset.mem_univ _, ?_⟩
        simpa only [final, Equiv.apply_symm_apply, allPorts, Sum.elim_inr] using hu
  have hSame (q : Fin r) (s : Slots) : Disjoint (capPorts q).finsetCells (collar s.1 s.2).finsetCells :=
    hCross.mono ((hCapMem q).trans Finset.subset_union_right)
      ((hColMem s.1 s.2).trans (fun u hu => Finset.mem_biUnion.mpr ⟨s.1.val, s.1.property, hu⟩))
  have hDisjAll : Pairwise (fun p q => Disjoint (allPorts p).finsetCells (allPorts q).finsetCells) := by
    intro p q hn
    cases p with
    | inl p =>
      cases q with
      | inl q => exact hPD (fun h => hn (congrArg Sum.inl h))
      | inr q => exact hSame p q
    | inr p =>
      cases q with
      | inl q => exact (hSame q p).symm
      | inr q =>
        obtain ⟨p, i⟩ := p
        obtain ⟨q, j⟩ := q
        by_cases h : p = q
        · subst q
          exact (hCollar p).2.2.1 (fun he => hn (congrArg (fun f => Sum.inr (⟨p, f⟩ : Slots)) he))
        · exact (hCollarPair p.property q.property (fun he => h (Subtype.ext he))).mono (hColMem p i) (hColMem q j)
  have hPort (q : Fin r ⊕ Slots) : (allPorts q).lower movie = start ∧ ∃ j, j ≠ movie ∧
      ((M : ℕ) : ℤ) ∣ (allPorts q).upper j - (allPorts q).lower j := by
    cases q with
    | inl q => exact hPOut q
    | inr s =>
      have hh := (hCollar s.1).2.1 s.2
      have hDiv : (M : ℤ) ∣ (W : ℤ) := by exact_mod_cast hWDvd
      refine ⟨hh.2.2.2.1, movie.succAbove s.2.val.1, Fin.succAbove_ne _ _, ?_⟩
      change (M : ℤ) ∣ (collar s.1 s.2).upper (movie.succAbove s.2.val.1) -
        (collar s.1 s.2).lower (movie.succAbove s.2.val.1)
      rw [hh.2.2.1]
      exact hDiv
  refine ⟨k, n, a, final, hK, hN, hType, hArrayDisj, (fun q => hPort (label q)),
    (fun q => hAllWidth (label q)), (fun q => hClearPort (label q)),
    (fun _ _ hne => hDisjAll (label.injective.ne hne)), ?_, ?_, ?_⟩
  · rw [hFinRead]
    exact Finset.disjoint_union_right.mpr ⟨hAD, hCross.mono_left Finset.subset_union_left⟩
  · rw [hFinRead, ← Finset.union_assoc]
    exact hInsideAll
  · rw [hFinRead, ← Finset.union_assoc]
    exact hAll

theorem TwoAxisCondition.exists_constructedCollaredOuterCap_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ minimum capHeight scale : ℕ, 0 < minimum ∧ 0 < capHeight ∧ 0 < scale ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ConstructedCollaredOuterCapAtScale P M movie minimum capHeight scale := by
  obtain ⟨minimum, height, scaleMin, hMinimum, hHeight, cap⟩ := hP.exists_constructedCollaredOuterCapAtScale_four M hM movie
  obtain ⟨scale, hScale, hPos, hPhase⟩ := exists_phaseOneScale_ge M scaleMin
  exact ⟨minimum, height, scale, hMinimum, hHeight, hPos, hPhase, cap scale hScale hPhase⟩

end ContinuousRectangleTilings
