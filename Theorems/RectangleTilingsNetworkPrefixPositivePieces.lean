import Theorems.RectangleTilingsEventBands
import Theorems.RectangleTilingsNeutralShellThree

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- One threshold works for all transport and unrestricted base axes.
The literal prefix height need only exceed the threshold. -/
theorem TwoAxisCondition.exists_networkPrefixPrism_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (free : Fin 3) (B : HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (C : ℤ) ≤ B.upper free - B.lower free →
      (∀ j, B.lower j ≤ B.upper j) →
      (∀ j ≠ free, (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P (extrudedRegion i start front B.finsetCells) := by
  classical
  have hLocal (s : Fin 4 × Fin 3) := hP.exists_twoAxisBandTiling_threshold
    (i := s.1) (j := s.1.succAbove s.2) (Fin.succAbove_ne _ _).symm
  choose cut hFill using hLocal
  let C := (Finset.univ.sup cut) + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM i free B start front hFront hFree hB hPeriodic
  have hc : cut (i, free) ≤ C :=
    (Finset.le_sup (f := cut) (Finset.mem_univ (i, free))).trans (Nat.le_add_right _ _)
  rw [extrudedRegion_box]
  apply hFill (i, free) (extrudedBox i start front B)
  · simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.ofNat_le.mpr (hc.trans hFront)
  · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      (Int.ofNat_le.mpr hc).trans hFree
  · exact extrudedBox_ordered i start front B hB
  · intro R hR k hki hkj
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    have hj : j ≠ free := fun h => hkj (congrArg i.succAbove h)
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact (Int.natCast_dvd_natCast.mpr (hM R hR (i.succAbove j))).trans (hPeriodic j hj)

/-- The actual disjoint network and room cells tile positively below
the literal event, even if different cells use different periodic axes. -/
theorem TwoAxisCondition.exists_networkPrefixCells_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (cells : Finset ι) (B : ι → HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (cells : Set ι).PairwiseDisjoint (fun c => (B c).finsetCells) →
      (∀ c ∈ cells, ∀ j, (C : ℤ) ≤ (B c).upper j - (B c).lower j) →
      (∀ c ∈ cells, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (B c).upper j - (B c).lower j) →
      FiniteRegionTiling P (extrudedRegion i start front (cells.biUnion fun c => (B c).finsetCells)) := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨C, hC, fun M hM i cells B start front hFront hDisj hWide hPeriod => ?_⟩
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro c hc d hd hcd
    exact extrudedRegion_disjoint i start front (hDisj hc hd hcd)
  · intro c hc
    obtain ⟨free, hFree⟩ := hPeriod c hc
    exact hFill M hM i free (B c) start front hFront (hWide c hc free)
      (fun j => sub_nonneg.mp ((Int.natCast_nonneg C).trans (hWide c hc j))) hFree

private theorem extrudedRegion_disjoint_of_base (i : Fin 4) (start₁ start₂ : ℤ) (height₁ height₂ : ℕ)
    {A B : Finset (Site 3)} (h : Disjoint A B) :
    Disjoint (extrudedRegion i start₁ height₁ A) (extrudedRegion i start₂ height₂ B) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp h ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2
    ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2

/-- Positive lower and exterior pieces, in the exact regions used by
`prefixConverter_assemble`. The projected exterior tiling is lifted
through the common period; the network and rooms use their own fat cells. -/
theorem TwoAxisCondition.exists_networkPrefix_lower_exterior_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (cells : Finset ι) (B : ι → HalfOpenLatticeBox 3)
      (base input : Finset (Site 3)) (start : ℤ) (front rear : ℕ),
      let network := cells.biUnion fun c => (B c).finsetCells
      let arena := input ∪ network
      C ≤ front → M ∣ front + rear →
      (cells : Set ι).PairwiseDisjoint (fun c => (B c).finsetCells) →
      (∀ c ∈ cells, ∀ j, (C : ℤ) ≤ (B c).upper j - (B c).lower j) →
      (∀ c ∈ cells, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (B c).upper j - (B c).lower j) →
      Disjoint input network →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P i) (base \ arena) →
      let lower := extrudedRegion i start front (arena \ input)
      let exterior := extrudedRegion i start (front + rear) (base \ arena)
      FiniteRegionTiling P lower ∧ FiniteRegionTiling P exterior ∧
        Disjoint exterior lower ∧ FiniteRegionTiling P (exterior ∪ lower) := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixCells_threshold_four
  refine ⟨C, hC, fun M hM i cells B base input start front rear hFront hHeight hDisj hWide hPeriod
    hInput hExterior => ?_⟩
  let network := cells.biUnion fun c => (B c).finsetCells
  let arena := input ∪ network
  let lower := extrudedRegion i start front (arena \ input)
  let exterior := extrudedRegion i start (front + rear) (base \ arena)
  have he : arena \ input = network := by
    ext u
    simp only [arena, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun ⟨hu, hn⟩ => hu.resolve_left hn
    · exact fun hu => ⟨Or.inr hu, fun hv => Finset.disjoint_left.mp hInput hv hu⟩
  have hLower : FiniteRegionTiling P lower := by
    change FiniteRegionTiling P (extrudedRegion i start front (arena \ input))
    rw [he]
    exact hFill M hM i cells B start front hFront hDisj hWide hPeriod
  have hExt : FiniteRegionTiling P exterior :=
    hExterior.extruded i start (front + rear) (fun R hR => (hM R hR i).trans hHeight)
  have hSep : Disjoint exterior lower := by
    apply extrudedRegion_disjoint_of_base
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).1
  exact ⟨hLower, hExt, hSep, hExt.union hLower hSep⟩

/-- Overlay the two positive lower pieces with an upper filling that
omits literal exports. The exports remain exactly the declared
additional omissions of the whole converter. -/
theorem networkPrefix_assemble_with_exports {P : Finset (Box 4)}
    (i : Fin 4) (start : ℤ) (front rear : ℕ) (base arena input output : Finset (Site 3))
    (exports : Finset (Site 4))
    (hArena : arena ⊆ base) (hInput : input ⊆ arena) (hOutput : output ⊆ arena)
    (hExports : exports ⊆ extrudedRegion i (start + (front : ℤ)) rear (arena \ output))
    (hExterior : FiniteRegionTiling P (extrudedRegion i start (front + rear) (base \ arena)))
    (hLower : FiniteRegionTiling P (extrudedRegion i start front (arena \ input)))
    (hUpper : FiniteRegionTiling P
      (extrudedRegion i (start + (front : ℤ)) rear (arena \ output) \ exports)) :
    let holes := extrudedRegion i start front input ∪ extrudedRegion i (start + (front : ℤ)) rear output
    FiniteRegionTiling P (extrudedRegion i start (front + rear) base \ (holes ∪ exports)) := by
  let exterior := extrudedRegion i start (front + rear) (base \ arena)
  let lower := extrudedRegion i start front (arena \ input)
  let upper := extrudedRegion i (start + (front : ℤ)) rear (arena \ output)
  let holes := extrudedRegion i start front input ∪ extrudedRegion i (start + (front : ℤ)) rear output
  obtain ⟨hLU, hExt, hCover⟩ :=
    prefixConverter_region_partition i start front rear base arena input output hArena hInput hOutput
  have hLU' : Disjoint lower upper := hLU
  have hExt' : Disjoint exterior (lower ∪ upper) := hExt
  have hCover' : exterior ∪ (lower ∪ upper) = extrudedRegion i start (front + rear) base \ holes := hCover
  have hSub : lower ∪ (upper \ exports) ⊆ lower ∪ upper :=
    Finset.union_subset Finset.subset_union_left (Finset.sdiff_subset.trans Finset.subset_union_right)
  have hJoin := hExterior.union (hLower.union hUpper (hLU'.mono_right Finset.sdiff_subset))
    (hExt'.mono_right hSub)
  have he :
      exterior ∪ (lower ∪ (upper \ exports)) = (exterior ∪ (lower ∪ upper)) \ exports := by
    ext u
    have hEL : u ∈ exterior → u ∉ exports := fun hu hv =>
      Finset.disjoint_left.mp hExt' hu (Finset.mem_union_right _ (hExports hv))
    have hLL : u ∈ lower → u ∉ exports := fun hu hv => Finset.disjoint_left.mp hLU' hu (hExports hv)
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  change FiniteRegionTiling P (exterior ∪ (lower ∪ (upper \ exports))) at hJoin
  have hDiff : (extrudedRegion i start (front + rear) base \ holes) \ exports =
      extrudedRegion i start (front + rear) base \ (holes ∪ exports) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [he, hCover', hDiff] at hJoin
  exact hJoin

private theorem networkPrefix_periodicMarginShell_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) :
    ∃ C : ℕ, ∀ (D Q : HalfOpenLatticeBox 3), Q.IsNestedIn D →
      (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j) →
      (∀ j, Q.lower j = D.lower j ∨
        ((C : ℤ) ≤ Q.lower j - D.lower j ∧ (M : ℤ) ∣ Q.lower j - D.lower j)) →
      (∀ j, Q.upper j = D.upper j ∨
        ((C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j)) →
      FiniteRegionTiling P (D.finsetCells \ Q.finsetCells) := by
  obtain ⟨C, hFill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨C, fun D Q hNest hQ hlo hhi => ?_⟩
  have hD (j : Fin 3) : (C : ℤ) ≤ D.upper j - D.lower j := by
    have h := hNest j
    have hw := hQ j
    omega
  apply finiteRegionTiling_shell_of_slabs hNest
  intro j side
  let B := shellSlab D Q j side
  have hNormal : B.upper j - B.lower j = 0 ∨
      ((C : ℤ) ≤ B.upper j - B.lower j ∧ (M : ℤ) ∣ B.upper j - B.lower j) := by
    dsimp only [B]
    rw [shellSlab_normal_width]
    cases side
    · exact (hlo j).imp (fun h => sub_eq_zero.mpr h) id
    · exact (hhi j).imp (fun h => sub_eq_zero.mpr h.symm) id
  rcases hNormal with hZero | ⟨hFat, hPeriod⟩
  · have hEmpty : B.finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := (B.mem_finsetCells_iff u).mp hu j
      omega
    change FiniteRegionTiling P B.finsetCells
    rw [hEmpty]
    exact FiniteRegionTiling.empty P
  · apply hFill B _ ⟨j, hPeriod⟩
    intro k
    by_cases he : k = j
    · subst k
      exact hFat
    · dsimp only [B]
      rw [shellSlab_transverse_width D Q he side]
      split
      · exact hQ k
      · exact hD k

/-- A prepared residue window touching the upper transport face can be
left as one literal port. Its transverse shell fills by projected
original rectangles, then lifts through its whole periodic support. -/
theorem TwoAxisCondition.exists_networkPrefixUpperWindow_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ (normal : Fin 4) (transport : Fin 3)
      (D Q : HalfOpenLatticeBox 3) (s : ℤ) (L : ℕ),
      M ∣ L → Q.IsNestedIn D → Q.upper transport = D.upper transport →
      (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j) →
      (∀ j, Q.lower j = D.lower j ∨
        ((C : ℤ) ≤ Q.lower j - D.lower j ∧ (M : ℤ) ∣ Q.lower j - D.lower j)) →
      (∀ j, Q.upper j = D.upper j ∨
        ((C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j)) →
      let full := extrudedRegion normal s L D.finsetCells
      let port := extrudedRegion normal s L Q.finsetCells
      port ⊆ full ∧ FiniteRegionTiling P (full \ port) ∧
      finiteRegionCharge P port = finiteRegionCharge P full ∧
      (extrudedBox normal s L Q).upper (normal.succAbove transport) = D.upper transport := by
  classical
  have hf (normal : Fin 4) :=
    networkPrefix_periodicMarginShell_three (hP.deleteAxisPalette normal) M (by
      intro R hR j
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
      exact hM S hS (normal.succAbove j))
  choose cut hFill using hf
  let C := Finset.univ.sup cut + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro normal transport D Q s L hL hNest hTop hQ hlo hhi
  let full := extrudedRegion normal s L D.finsetCells
  let port := extrudedRegion normal s L Q.finsetCells
  have hc : (cut normal : ℤ) ≤ C :=
    Int.ofNat_le.mpr ((Finset.le_sup (f := cut) (Finset.mem_univ normal)).trans (Nat.le_add_right _ _))
  have hp : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P normal)
      (D.finsetCells \ Q.finsetCells) :=
    hFill normal D Q hNest (fun j => hc.trans (hQ j))
      (fun j => (hlo j).imp_right (fun h => ⟨hc.trans h.1, h.2⟩))
      (fun j => (hhi j).imp_right (fun h => ⟨hc.trans h.1, h.2⟩))
  have he : full \ port = extrudedRegion normal s L (D.finsetCells \ Q.finsetCells) := by
    ext u
    simp only [full, port, Finset.mem_sdiff, mem_extrudedRegion]
    tauto
  have hSub : port ⊆ full := by
    intro u hu
    obtain ⟨hl, hh, hq⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hh, hNest.finsetCells_subset hq⟩
  have hTile : FiniteRegionTiling P (full \ port) := he.symm ▸
    hp.extruded normal s L (fun R hR => (hM R hR normal).trans hL)
  have hq := finiteRegionCharge_sdiff_of_subset P full port hSub
  rw [hTile.charge_eq_zero] at hq
  exact ⟨hSub, hTile, (sub_eq_zero.mp hq.symm).symm, by simpa only [extrudedBox_transverse_upper] using hTop⟩

/-- Choose a bounded residue window at the upper transport face. Its
other lower faces have the prescribed period-correct offsets, and
all positive shell margins are period divisible. -/
theorem exists_networkPrefixUpperResidueWindow (M : ℕ+) (C : ℕ) (transport : Fin 3)
    (D : HalfOpenLatticeBox 3) (gap : Fin 3 → ℤ)
    (hTop : 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport)
    (hGap : ∀ j ≠ transport, (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
      gap j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j) :
    ∃ Q : HalfOpenLatticeBox 3, Q.IsNestedIn D ∧ Q.upper transport = D.upper transport ∧
      (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
      (∀ j, (C : ℤ) ≤ Q.lower j - D.lower j ∧ (M : ℤ) ∣ Q.lower j - D.lower j) ∧
      (∀ j ≠ transport, Q.lower j - D.lower j = gap j ∧
        (C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j) := by
  let len (j : Fin 3) := D.upper j - D.lower j
  let w (j : Fin 3) := (C : ℤ) + (len j - C) % (M : ℤ)
  let left (j : Fin 3) := if j = transport then len j - w j else gap j
  let Q : HalfOpenLatticeBox 3 := ⟨fun j => D.lower j + left j, fun j => D.lower j + left j + w j⟩
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hW (j : Fin 3) : (C : ℤ) ≤ w j ∧ w j < (C : ℤ) + (M : ℤ) := by
    have hlo := Int.emod_nonneg (len j - C) hM.ne'
    have hhi := Int.emod_lt_of_pos (len j - C) hM
    dsimp only [w]
    omega
  have hRest (j : Fin 3) : (M : ℤ) ∣ len j - w j := by
    refine ⟨(len j - C) / (M : ℤ), ?_⟩
    have h := Int.emod_add_mul_ediv (len j - C) (M : ℤ)
    dsimp only [w]
    omega
  have hWidth (j : Fin 3) : Q.upper j - Q.lower j = w j := by
    change (D.lower j + left j) + w j - (D.lower j + left j) = w j
    omega
  have hLeft (j : Fin 3) : Q.lower j - D.lower j = left j := by
    change D.lower j + left j - D.lower j = left j
    omega
  have hRight (j : Fin 3) : D.upper j - Q.upper j = len j - w j - left j := by
    change D.upper j - (D.lower j + left j + w j) = (D.upper j - D.lower j) - w j - left j
    omega
  have hL (j : Fin 3) : (C : ℤ) ≤ left j ∧ (M : ℤ) ∣ left j := by
    by_cases hj : j = transport
    · subst j
      simp only [left, if_pos rfl]
      have hTop' : 2 * (C : ℤ) + (M : ℤ) ≤ len transport := hTop
      exact ⟨by have := (hW transport).2; omega, hRest transport⟩
    · exact ⟨by simpa only [left, if_neg hj] using (hGap j hj).1,
        by simpa only [left, if_neg hj] using (hGap j hj).2.1⟩
  have hR (j : Fin 3) (hj : j ≠ transport) :
      (C : ℤ) ≤ len j - w j - left j ∧ (M : ℤ) ∣ len j - w j - left j := by
    have hFit : gap j + 2 * (C : ℤ) + (M : ℤ) ≤ len j := (hGap j hj).2.2
    have hw := (hW j).2
    simp only [left, if_neg hj]
    exact ⟨by omega, dvd_sub (hRest j) (hGap j hj).2.1⟩
  have hEnd : Q.upper transport = D.upper transport := by
    have h := hRight transport
    simp only [left, if_pos rfl, sub_self] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨Q, ?_, hEnd, ?_, ?_, ?_⟩
  · intro j
    have hl := hLeft j
    have hw := hWidth j
    have hnon : (0 : ℤ) ≤ C := Int.natCast_nonneg _
    have hl' := (hL j).1
    have hw' := (hW j).1
    refine ⟨by omega, by omega, ?_⟩
    by_cases he : j = transport
    · subst j
      exact hEnd.le
    · have hr := hRight j
      have hr' := (hR j he).1
      omega
  · intro j
    rw [hWidth]
    exact hW j
  · intro j
    rw [hLeft]
    exact hL j
  · intro j hj
    rw [hLeft, hRight]
    exact ⟨if_neg hj, hR j hj⟩

/-- Original tiles fill a one-periodic-side primitive up to a bounded
rectangular port on its literal top face, at any permitted lateral
window. The extrusion preserves the primitive's entire periodic support. -/
theorem TwoAxisCondition.exists_networkPrefixUpperPort_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (normal : Fin 4) (transport : Fin 3)
      (D : HalfOpenLatticeBox 3) (gap : Fin 3 → ℤ) (s : ℤ) (L : ℕ),
      (M : ℕ) ∣ L → 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport →
      (∀ j ≠ transport, (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j) →
      ∃ Q : HalfOpenLatticeBox 3, Q.IsNestedIn D ∧ Q.upper transport = D.upper transport ∧
        (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        (∀ j ≠ transport, Q.lower j - D.lower j = gap j) ∧
        let full := extrudedRegion normal s L D.finsetCells
        let port := extrudedRegion normal s L Q.finsetCells
        port ⊆ full ∧ FiniteRegionTiling P (full \ port) ∧
        finiteRegionCharge P port = finiteRegionCharge P full := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixUpperWindow_threshold_four M hM
  refine ⟨C, hC, fun normal transport D gap s L hL hTop hGap => ?_⟩
  obtain ⟨Q, hNest, hEnd, hW, hLo, hHi⟩ := exists_networkPrefixUpperResidueWindow M C transport D gap hTop hGap
  have hRight (j : Fin 3) : Q.upper j = D.upper j ∨
      ((C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j) := by
    by_cases he : j = transport
    · exact Or.inl (he.symm ▸ hEnd)
    · exact Or.inr (hHi j he).2
  obtain ⟨hSub, hTile, hCharge, _⟩ := hFill normal transport D Q s L hL hNest hEnd
    (fun j => (hW j).1) (fun j => Or.inr (hLo j)) hRight
  exact ⟨Q, hNest, hEnd, hW, (fun j hj => (hHi j hj).1), hSub, hTile, hCharge⟩

theorem networkPrefix_disjointExportUnion {P : Finset (Box 4)} {ι : Type*}
    (I : Finset ι) (full reserve : ι → Finset (Site 4))
    (hDisj : (I : Set ι).PairwiseDisjoint full)
    (hSub : ∀ j ∈ I, reserve j ⊆ full j)
    (hTile : ∀ j ∈ I, FiniteRegionTiling P (full j \ reserve j)) :
    let total := I.biUnion full
    let ports := I.biUnion reserve
    ports ⊆ total ∧ (I : Set ι).PairwiseDisjoint reserve ∧
      FiniteRegionTiling P (total \ ports) ∧ finiteRegionCharge P ports = finiteRegionCharge P total := by
  let total := I.biUnion full
  let ports := I.biUnion reserve
  have hAllSub : ports ⊆ total := by
    intro u hu
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨t, ht, hSub t ht hu⟩
  have hAllDisj : (I : Set ι).PairwiseDisjoint reserve :=
    fun t ht s hs hts => (hDisj ht hs hts).mono (hSub t ht) (hSub s hs)
  have hEq : I.biUnion (fun t => full t \ reserve t) = total \ ports := by
    ext u
    simp only [total, ports, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ht, hU, hNot⟩
      refine ⟨⟨t, ht, hU⟩, ?_⟩
      rintro ⟨s, hs, hUs⟩
      by_cases he : t = s
      · subst s
        exact hNot hUs
      · exact Finset.disjoint_left.mp (hDisj ht hs he) hU (hSub s hs hUs)
    · rintro ⟨⟨t, ht, hU⟩, hN⟩
      exact ⟨t, ht, hU, fun h => hN ⟨t, ht, h⟩⟩
  have hFill : FiniteRegionTiling P (total \ ports) := by
    rw [← hEq]
    apply FiniteRegionTiling.biUnion
    · intro t ht s hs hts
      exact (hDisj ht hs hts).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hTile
  have hq := finiteRegionCharge_sdiff_of_subset P total ports hAllSub
  rw [hFill.charge_eq_zero] at hq
  exact ⟨hAllSub, hAllDisj, hFill, (sub_eq_zero.mp hq.symm).symm⟩

/-- Fill a finite prepared family of upper primitives. Their emitted
rectangular windows are disjoint, lie on one literal final face, and
retain the primitive-specific periodic normal supports. -/
theorem TwoAxisCondition.exists_networkPrefixUpperFamily_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (cells : Finset ι) (i : Fin 4) (finalTop : ℤ)
      (normal : ι → Fin 4) (transport : ι → Fin 3) (D : ι → HalfOpenLatticeBox 3)
      (gap : ι → Fin 3 → ℤ) (start : ι → ℤ) (length : ι → ℕ),
      let full := fun t => extrudedRegion (normal t) (start t) (length t) (D t).finsetCells
      (cells : Set ι).PairwiseDisjoint full →
      (∀ t ∈ cells, (normal t).succAbove (transport t) = i ∧ (D t).upper (transport t) = finalTop) →
      (∀ t ∈ cells, (M : ℕ) ∣ length t) →
      (∀ t ∈ cells, 2 * (C : ℤ) + (M : ℤ) ≤ (D t).upper (transport t) - (D t).lower (transport t)) →
      (∀ t ∈ cells, ∀ j ≠ transport t, (C : ℤ) ≤ gap t j ∧ (M : ℤ) ∣ gap t j ∧
        gap t j + 2 * (C : ℤ) + (M : ℤ) ≤ (D t).upper j - (D t).lower j) →
      ∃ Q : ↥cells → HalfOpenLatticeBox 3,
        let ports := fun t : ↥cells => extrudedRegion (normal t.val) (start t.val) (length t.val) (Q t).finsetCells
        let exports := (Finset.univ : Finset ↥cells).biUnion ports
        (∀ t, (Q t).IsNestedIn (D t.val) ∧
          (extrudedBox (normal t.val) (start t.val) (length t.val) (Q t)).upper i = finalTop ∧
          (∀ j, (C : ℤ) ≤ (Q t).upper j - (Q t).lower j ∧
            (Q t).upper j - (Q t).lower j < (C : ℤ) + (M : ℤ)) ∧
          (∀ j ≠ transport t.val, (Q t).lower j - (D t.val).lower j = gap t.val j)) ∧
        (Set.univ : Set ↥cells).PairwiseDisjoint ports ∧
        exports ⊆ cells.biUnion full ∧
        FiniteRegionTiling P (cells.biUnion full \ exports) ∧
        finiteRegionCharge P exports = finiteRegionCharge P (cells.biUnion full) := by
  classical
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixUpperPort_threshold_four M hM
  refine ⟨C, hC, ?_⟩
  intro ι cells i finalTop normal transport D gap start length
  dsimp only
  intro hDisj hFaces hPeriod hDepth hGap
  have h (t : ↥cells) :=
    hFill (normal t.val) (transport t.val) (D t.val) (gap t.val) (start t.val) (length t.val)
      (hPeriod t.val t.property) (hDepth t.val t.property) (hGap t.val t.property)
  choose Q hQ using h
  let full (t : ι) := extrudedRegion (normal t) (start t) (length t) (D t).finsetCells
  let ports (t : ↥cells) := extrudedRegion (normal t.val) (start t.val) (length t.val) (Q t).finsetCells
  let I : Finset ↥cells := Finset.univ
  have hWhole : I.biUnion (fun t => full t.val) = cells.biUnion full := by
    ext u
    constructor
    · intro hu
      obtain ⟨t, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨t.val, t.property, hu⟩
    · intro hu
      obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hu⟩
  have hPrimitiveDisj : (I : Set ↥cells).PairwiseDisjoint (fun t => full t.val) :=
    fun t _ s _ hts => hDisj t.property s.property (fun he => hts (Subtype.ext he))
  obtain ⟨hSub, hPortDisj, hTile, hCharge⟩ := networkPrefix_disjointExportUnion I
    (fun t => full t.val) ports hPrimitiveDisj (fun t _ => (hQ t).2.2.2.2.1)
    (fun t _ => (hQ t).2.2.2.2.2.1)
  change I.biUnion ports ⊆ I.biUnion (fun t => full t.val) at hSub
  change FiniteRegionTiling P (I.biUnion (fun t => full t.val) \ I.biUnion ports) at hTile
  change finiteRegionCharge P (I.biUnion ports) = finiteRegionCharge P (I.biUnion fun t => full t.val) at hCharge
  rw [hWhole] at hSub hTile hCharge
  refine ⟨Q, ?_, by simpa [I] using hPortDisj, hSub, hTile, hCharge⟩
  intro t
  obtain ⟨hNest, hTop, hWidth, hLane, _⟩ := hQ t
  obtain ⟨hAxis, hFace⟩ := hFaces t.val t.property
  refine ⟨hNest, ?_, hWidth, hLane⟩
  rw [← hAxis, extrudedBox_transverse_upper, hTop, hFace]

/-- View an actual upper primitive along its selected periodic base
axis. Re-extrusion recovers the same region, and the transport faces
stay at the original literal heights. -/
theorem networkPrefix_reaxis_primitive (i : Fin 4) (start : ℤ) (height M : ℕ)
    (B : HalfOpenLatticeBox 3) (periodic : Fin 3)
    (hOrder : B.lower periodic ≤ B.upper periodic)
    (hPeriod : (M : ℤ) ∣ B.upper periodic - B.lower periodic) :
    let normal := i.succAbove periodic
    ∃ (transport : Fin 3) (D : HalfOpenLatticeBox 3) (L : ℕ),
      normal.succAbove transport = i ∧
      D.lower transport = start ∧ D.upper transport = start + (height : ℤ) ∧
      B.lower periodic + (L : ℤ) = B.upper periodic ∧ M ∣ L ∧
      extrudedRegion normal (B.lower periodic) L D.finsetCells = extrudedRegion i start height B.finsetCells := by
  let normal := i.succAbove periodic
  let C := extrudedBox i start height B
  let D : HalfOpenLatticeBox 3 := ⟨Fin.removeNth normal C.lower, Fin.removeNth normal C.upper⟩
  let L := (B.upper periodic - B.lower periodic).toNat
  obtain ⟨transport, hAxis⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne i periodic).symm
  change normal.succAbove transport = i at hAxis
  have hLen : (L : ℤ) = B.upper periodic - B.lower periodic := Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)
  have hEnd : B.lower periodic + (L : ℤ) = B.upper periodic := by omega
  have hDiv : M ∣ L := Int.natCast_dvd_natCast.mp (by rw [hLen]; exact hPeriod)
  refine ⟨transport, D, L, hAxis, ?_, ?_, hEnd, hDiv, ?_⟩
  · change C.lower (normal.succAbove transport) = start
    rw [hAxis]
    exact extrudedBox_normal_lower i start height B
  · change C.upper (normal.succAbove transport) = start + (height : ℤ)
    rw [hAxis]
    exact extrudedBox_normal_upper i start height B
  · rw [extrudedRegion_box, extrudedRegion_box]
    change (extrudedBox normal (B.lower periodic) L D).finsetCells = C.finsetCells
    congr 1
    apply HalfOpenLatticeBox.ext
    · funext k
      by_cases hk : k = normal
      · subst k
        rw [extrudedBox_normal_lower]
        exact (extrudedBox_transverse_lower i start height B periodic).symm
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [extrudedBox_transverse_lower]
        rfl
    · funext k
      by_cases hk : k = normal
      · subst k
        rw [extrudedBox_normal_upper, hEnd]
        exact (extrudedBox_transverse_upper i start height B periodic).symm
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [extrudedBox_transverse_upper]
        rfl

end ContinuousRectangleTilings

