import Theorems.RectangleTilingsCountedTrackShoulders
import Theorems.RectangleTilingsCapRoomTemplate
import Theorems.RectangleTilingsShoulderProtectedStretch
import Theorems.RectangleTilingsUniformOuterCapCover

/-! A compact auxiliary core around fixed track footprints has a bound
chosen before the actual guard shoulders. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

theorem AuxiliaryBasePrimitiveCover.stretch_exact
    {M width limit : ℕ} {U : Finset (Site 3)} (A : AuxiliaryBasePrimitiveCover M width limit U) (hWidth : 0 < width)
    (g : Fin 3 → ℤ → ℤ) (hg : ∀ j, StrictMono (g j)) (hM : ∀ j u, g j u ≡ u [ZMOD (M : ℤ)]) :
    ∃ D : AuxiliaryBasePrimitiveCover M width limit (stretchRegion g U), D.count = A.count := by
  let B (p : Fin A.count) := stretchedLatticeBox g (A.box p)
  have hPos (p : Fin A.count) (j : Fin 3) : (A.box p).lower j < (A.box p).upper j := by
    by_cases h : j = A.normal p
    · subst j
      exact (A.geometry p).supportPositive
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hWidth).trans_le ((A.geometry p).transverseFat j h))
  have hPrim (p : Fin A.count) : AuxiliaryPeriodicPrimitive M width (B p) (A.normal p) := by
    let j := A.normal p
    refine ⟨hg j (hPos p j), ?_, fun j hj => ((A.geometry p).transverseFat j hj).trans
      (intervalLength_le_of_strictMono _ (hg j) (hPos p j).le)⟩
    have h := (hM j ((A.box p).upper j)).sub (hM j ((A.box p).lower j))
    exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (A.geometry p).supportPeriod))
  have hDisjoint : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    intro p q hpq
    change Disjoint (stretchedLatticeBox g (A.box p)).finsetCells (stretchedLatticeBox g (A.box q)).finsetCells
    rw [← stretchRegion_box g hg, ← stretchRegion_box g hg]
    exact wireGridLiftCells_disjoint g hg (A.disjoint hpq)
  have hCover : Finset.univ.biUnion (fun p => (B p).finsetCells) = stretchRegion g U := by
    calc
      _ = Finset.univ.biUnion (fun p => stretchRegion g (A.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => (stretchRegion_box g hg (A.box p)).symm
      _ = stretchRegion g (Finset.univ.biUnion fun p => (A.box p).finsetCells) := (stretchRegion_biUnion g _ _).symm
      _ = _ := congrArg (stretchRegion g) A.cover
  exact ⟨⟨A.count, A.count_le, B, A.normal, hPrim, hDisjoint, hCover⟩, rfl⟩

theorem exists_countedFixedTrackCore (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ)
    (hWidth : 0 < width) (hc : width ≤ c) (hd : width ≤ d) :
    ∀ countBound rawBound : ℕ, ∃ limit : ℕ,
    ∀ shoulder : ℕ, ∃ separation : ℕ,
    ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι) (F : ι → HalfOpenLatticeBox 3),
    I.card ≤ countBound → (∀ j, (separation : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p ∈ I, (F p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (F p).upper j - (F p).lower j ≤ (rawBound : ℤ)) →
    (∀ p ∈ I, ∀ j, B.lower j + (separation : ℤ) ≤ (F p).lower j ∧
      (F p).upper j + (separation : ℤ) ≤ B.upper j) →
    ((I : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (separation : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (F p).IsNestedIn (E p) ∧ (E p).IsNestedIn B) ∧
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) ∧
      (∀ p ∈ I, ∀ j,
        ((shoulder : ℤ) ≤ (F p).lower j - (E p).lower j ∧ (M : ℤ) ∣ (F p).lower j - (E p).lower j) ∧
        ((shoulder : ℤ) ≤ (E p).upper j - (F p).upper j ∧ (M : ℤ) ∣ (E p).upper j - (F p).upper j)) ∧
      let U := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
      (finiteRegionCharge (periodPalette M) U = 0 → Nonempty (AuxiliaryBasePrimitiveCover M width limit U)) := by
  obtain ⟨minimum, hMinimum, solve⟩ := exists_uniform_outerCapAuxiliaryCover M c d hcd width hc hd
  let period : ℕ+ := ⟨(M : ℕ) * (c : ℕ) * (d : ℕ), Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos⟩
  have hMPeriod : (M : ℕ) ∣ (period : ℕ) := dvd_mul_right _ _ |>.trans (dvd_mul_right _ _)
  intro countBound rawBound
  let cutCount := 2 + countBound * 2
  let small := max 1 rawBound
  let padding := minimum
  let compactBound := cutCount * (small + (period : ℕ)) + 2 * (padding + (period : ℕ))
  obtain ⟨fat, margin, limit, _hFat, fill⟩ := solve countBound compactBound
  let large := max small (max fat (margin + 2 * (padding + (period : ℕ))))
  refine ⟨limit, ?_⟩
  intro shoulder
  let late := shoulder * (period : ℕ) + (period : ℕ)
  have hLate : shoulder ≤ late := (Nat.le_mul_of_pos_right _ period.pos).trans (Nat.le_add_right _ _)
  let threshold := large + (period : ℕ) + 2 * late
  let separation := cutCount * threshold + 1
  refine ⟨separation, ?_⟩
  intro ι B I F hCount hLarge hNest hBound hWall hSep
  let levels := cohortChartCuts (fun _ : Unit => B) (fun _ : Unit => I) (fun _ : Unit => F)
  have hLevelCount (j : Fin 3) : (levels j).card ≤ cutCount := by
    simpa only [levels, Fintype.card_unit, one_mul, cutCount] using
      cohortChartCuts_card_le (fun _ : Unit => B) (fun _ : Unit => I) (fun _ : Unit => F)
        (N := 1) (by simp) (fun _ => hCount) j
  have hBoxCuts (j : Fin 3) : B.lower j ∈ levels j ∧ B.upper j ∈ levels j :=
    cohortChartCuts_box (fun _ : Unit => B) (fun _ : Unit => I) (fun _ : Unit => F) () j
  have hTrackCuts (p : ↥I) (j : Fin 3) : (F p.val).lower j ∈ levels j ∧ (F p.val).upper j ∈ levels j :=
    cohortChartCuts_hole (fun _ : Unit => B) (fun _ : Unit => I) (fun _ : Unit => F) () p.property j
  have hSmall : 0 < small := Nat.zero_lt_one.trans_le (le_max_left _ _)
  let C (j : Fin 3) := Classical.choice (exists_twoScaleCutCompression (levels j) period small large threshold late hSmall
    (le_max_left _ _) le_rfl (dvd_add (dvd_mul_left _ _) (dvd_refl _)))
  let g (j : Fin 3) := (C j).stretch
  have hg (j : Fin 3) : StrictMono (g j) := (C j).mono
  have hPhase (j : Fin 3) (u : ℤ) : g j u ≡ u [ZMOD (M : ℤ)] :=
    ((C j).phase u).of_dvd (Int.natCast_dvd_natCast.mpr hMPeriod)
  let base : HalfOpenLatticeBox 3 := ⟨fun j => (C j).compressed (B.lower j), fun j => (C j).compressed (B.upper j)⟩
  have hLevelGap (j : Fin 3) : (((levels j).card * threshold : ℕ) : ℤ) < separation :=
    Int.ofNat_lt.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (hLevelCount j)))
  have hWidthCompact (j : Fin 3) : (fat : ℤ) ≤ base.upper j - base.lower j := by
    obtain ⟨a, b, hAdj, ha, hb, hmark⟩ := exists_marked_latticeCut_gap (levels j) threshold (B.lower j) (B.upper j)
      (hBoxCuts j).1 (hBoxCuts j).2 ((hLevelGap j).trans_le (hLarge j))
    have hGap := ((C j).large_gap _ _ hAdj hmark).1
    have hl := (C j).le_compressed (hBoxCuts j).1 hAdj.1 ha
    have hu := (C j).le_compressed hAdj.2.1 (hBoxCuts j).2 hb
    have hf : (fat : ℤ) ≤ large := Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
    change (fat : ℤ) ≤ (C j).compressed (B.upper j) - (C j).compressed (B.lower j)
    omega
  have hReady (p : ↥I) (j : Fin 3) : Nonempty (CountedTrackShoulder (C j) padding ((F p.val).lower j) ((F p.val).upper j)) := by
    have hRoom := hWall p.val p.property j
    have hLo : (((levels j).card * threshold : ℕ) : ℤ) < (F p.val).lower j - B.lower j := by
      have := hLevelGap j; omega
    have hHi : (((levels j).card * threshold : ℕ) : ℤ) < B.upper j - (F p.val).upper j := by
      have := hLevelGap j; omega
    obtain ⟨E⟩ := exists_markedCutCluster (levels j) threshold ((F p.val).lower j) ((F p.val).upper j) (B.lower j) (B.upper j)
      (hTrackCuts p j).1 (hTrackCuts p j).2 (hBoxCuts j).1 (hBoxCuts j).2 hLo hHi
    have hRawThreshold : rawBound ≤ threshold :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hPadBig : padding + (period : ℕ) ≤ large := by
      apply le_trans (b := margin + 2 * (padding + (period : ℕ))) (by omega)
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact E.exists_countedTrackShoulder (C j) padding hMinimum hPadBig (hTrackCuts p j).1 (hTrackCuts p j).2
      ((hNest p.val p.property j).2.1) ((hBound p.val p.property j).trans (Int.ofNat_le.mpr hRawThreshold))
  let enclosure (p : ↥I) (j : Fin 3) := Classical.choice (hReady p j)
  let compactCore (p : ι) : HalfOpenLatticeBox 3 := if hp : p ∈ I then
    ⟨fun j => (enclosure ⟨p, hp⟩ j).lower, fun j => (enclosure ⟨p, hp⟩ j).upper⟩ else base
  let E (p : ι) := stretchedLatticeBox g (compactCore p)
  have hRead (p : ι) (hp : p ∈ I) : compactCore p =
      ⟨fun j => (enclosure ⟨p, hp⟩ j).lower, fun j => (enclosure ⟨p, hp⟩ j).upper⟩ := by simp [compactCore, hp]
  have hAllCuts (j : Fin 3) (z : ℤ) (hz : z ∈ levels j) : B.lower j ≤ z ∧ z ≤ B.upper j := by
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_union.mp ht with ht | ht
    · have ht' : z = B.lower j ∨ z = B.upper j := by simpa only [Finset.mem_insert, Finset.mem_singleton] using ht
      have hh := hLarge j
      have hn := Int.natCast_nonneg separation
      rcases ht' with rfl | rfl <;> omega
    · obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp ht
      have ht' : z = (F p).lower j ∨ z = (F p).upper j := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hp'
      have hh := hNest p hp j
      rcases ht' with rfl | rfl <;> omega
  have hCompactNest (p : ι) (hp : p ∈ I) : (compactCore p).IsNestedIn base := by
    intro j'
    rw [hRead p hp]
    let A := enclosure ⟨p, hp⟩ j'
    have hl := (C j').le_compressed (hBoxCuts j').1 A.cluster.leftAdjacent.1
      (hAllCuts j' _ A.cluster.leftAdjacent.1).1
    have hu := (C j').le_compressed A.cluster.rightAdjacent.2.1 (hBoxCuts j').2
      (hAllCuts j' _ A.cluster.rightAdjacent.2.1).2
    exact ⟨hl.trans A.lower_near.le, sub_nonneg.mp ((by positivity : 0 ≤ 2 * (padding : ℤ)).trans A.width.1), A.upper_near.le.trans hu⟩
  have hCompactSize (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (minimum : ℤ) ≤ (compactCore p).upper j - (compactCore p).lower j ∧
      (compactCore p).upper j - (compactCore p).lower j ≤ compactBound := by
    rw [hRead p hp]
    have hh := (enclosure ⟨p, hp⟩ j).width
    have hN : ((levels j).card : ℤ) ≤ cutCount := Int.ofNat_le.mpr (hLevelCount j)
    have hm := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (small : ℤ) + period)
    have hPad : (minimum : ℤ) ≤ 2 * (padding : ℤ) := by dsimp [padding]; omega
    exact ⟨hPad.trans hh.1, hh.2.trans (by push_cast [compactBound]; omega)⟩
  have hCompactClear (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (margin : ℤ) ≤ (compactCore p).lower j - base.lower j ∧
      (margin : ℤ) ≤ base.upper j - (compactCore p).upper j := by
    rw [hRead p hp]
    let G := enclosure ⟨p, hp⟩ j
    have hl := ((C j).large_gap _ _ G.cluster.leftAdjacent G.cluster.leftLarge).1
    have hr := ((C j).large_gap _ _ G.cluster.rightAdjacent G.cluster.rightLarge).1
    have hL := (C j).le_compressed (hBoxCuts j).1 G.cluster.leftAdjacent.1 (hAllCuts j _ G.cluster.leftAdjacent.1).1
    have hR := (C j).le_compressed G.cluster.rightAdjacent.2.1 (hBoxCuts j).2 (hAllCuts j _ G.cluster.rightAdjacent.2.1).2
    have hLarge : (margin : ℤ) + 2 * ((padding : ℤ) + period) ≤ large := by
      exact_mod_cast ((le_max_right fat (margin + 2 * (padding + (period : ℕ)))).trans (le_max_right small _))
    have hLow := G.lowerOffset.2
    have hHi := G.upperOffset.2
    change (margin : ℤ) ≤ G.lower - (C j).compressed (B.lower j) ∧
      (margin : ℤ) ≤ (C j).compressed (B.upper j) - G.upper
    omega
  have hCompactPair : (I : Set ι).Pairwise fun p q => (compactCore p).SeparatedBy (compactCore q) (margin : ℤ) := by
    intro p hp q hq hne
    have hm : (margin : ℤ) + 2 * ((padding : ℤ) + period) ≤ large := by
      exact_mod_cast ((le_max_right fat (margin + 2 * (padding + (period : ℕ)))).trans (le_max_right small _))
    obtain ⟨j, h | h⟩ := hSep hp hq hne
    · refine ⟨j, Or.inl ?_⟩
      change (F p).upper j + (separation : ℤ) ≤ (F q).lower j at h
      have hs' := hLevelGap j
      have hGap := (enclosure ⟨p, hp⟩ j).separated (enclosure ⟨q, hq⟩ j) (hTrackCuts ⟨p, hp⟩ j).2
        (hTrackCuts ⟨q, hq⟩ j).1 (by
          change (((levels j).card * threshold : ℕ) : ℤ) < (F q).lower j - (F p).upper j
          omega)
      rw [hRead p hp, hRead q hq]
      change (enclosure ⟨p, hp⟩ j).upper + (margin : ℤ) ≤ (enclosure ⟨q, hq⟩ j).lower
      omega
    · refine ⟨j, Or.inr ?_⟩
      change (F q).upper j + (separation : ℤ) ≤ (F p).lower j at h
      have hs' := hLevelGap j
      have hGap := (enclosure ⟨q, hq⟩ j).separated (enclosure ⟨p, hp⟩ j) (hTrackCuts ⟨q, hq⟩ j).2
        (hTrackCuts ⟨p, hp⟩ j).1 (by
          change (((levels j).card * threshold : ℕ) : ℤ) < (F p).lower j - (F q).upper j
          omega)
      rw [hRead p hp, hRead q hq]
      change (enclosure ⟨q, hq⟩ j).upper + (margin : ℤ) ≤ (enclosure ⟨p, hp⟩ j).lower
      omega
  have hBase : stretchedLatticeBox g base = B := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact (C j).recovers _ (hBoxCuts j).1
    · exact (C j).recovers _ (hBoxCuts j).2
  have hEnlarge (p : ι) (hp : p ∈ I) : ∀ j,
      ((shoulder : ℤ) ≤ (F p).lower j - (E p).lower j ∧ (M : ℤ) ∣ (F p).lower j - (E p).lower j) ∧
      ((shoulder : ℤ) ≤ (E p).upper j - (F p).upper j ∧ (M : ℤ) ∣ (E p).upper j - (F p).upper j) := by
    intro j
    let G := enclosure ⟨p, hp⟩ j
    have hMs : (M : ℤ) ∣ (period : ℤ) := Int.natCast_dvd_natCast.mpr hMPeriod
    dsimp only [E, stretchedLatticeBox]
    rw [hRead p hp]
    exact ⟨⟨(Int.ofNat_le.mpr hLate).trans G.lowerActual, hMs.trans G.lowerPeriod⟩,
      ⟨(Int.ofNat_le.mpr hLate).trans G.upperActual, hMs.trans G.upperPeriod⟩⟩
  have hRealNest (p : ι) (hp : p ∈ I) : (F p).IsNestedIn (E p) ∧ (E p).IsNestedIn B := by
    constructor
    · intro j
      obtain ⟨⟨hl, _⟩, hu, _⟩ := hEnlarge p hp j
      have hn : (0 : ℤ) ≤ shoulder := Int.natCast_nonneg _
      exact ⟨by omega, (hNest p hp j).2.1, by omega⟩
    · rw [← hBase]
      exact fun j => ⟨(hg j).monotone (hCompactNest p hp j).1,
        (hg j).monotone (hCompactNest p hp j).2.1, (hg j).monotone (hCompactNest p hp j).2.2⟩
  have hCompactDisj : (I : Set ι).PairwiseDisjoint fun p => (compactCore p).finsetCells :=
    fun _ hp _ hq hn => (hCompactPair hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  have hRealDisj : (I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells := by
    intro p hp q hq hn
    change Disjoint (stretchedLatticeBox g (compactCore p)).finsetCells (stretchedLatticeBox g (compactCore q)).finsetCells
    rw [← stretchRegion_box g hg, ← stretchRegion_box g hg]
    exact wireGridLiftCells_disjoint g hg (hCompactDisj hp hq hn)
  refine ⟨E, hRealNest, hRealDisj, hEnlarge, ?_⟩
  intro U hZero
  let core := base.finsetCells \ I.biUnion (fun p => (compactCore p).finsetCells)
  have hU : stretchRegion g core = U := by
    rw [stretchRegion_sdiff g hg, stretchRegion_box g hg, hBase, stretchRegion_biUnion]
    congr 1
    apply Finset.biUnion_congr rfl
    intro p _
    exact stretchRegion_box g hg (compactCore p)
  have hCharge := (periodPalette_twoAxisCondition M).finiteRegionCharge_stretchRegion_exact_three M
    (periodPalette_side_dvd M) g hg hPhase core
  rw [hU, hZero] at hCharge
  obtain ⟨cover⟩ := fill base I compactCore hCount hWidthCompact hCompactNest hCompactSize
    (fun p hp j => ⟨Or.inr (hCompactClear p hp j).1, Or.inr (hCompactClear p hp j).2⟩) hCompactPair
    ((auxiliaryBarPalette_zeroCharge_iff M c d hcd core).mpr hCharge.symm)
  obtain ⟨live, _⟩ := cover.stretch_exact hWidth g hg hPhase
  exact ⟨live.castRegion hU⟩

end ContinuousRectangleTilings
