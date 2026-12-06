import Theorems.RectangleTilingsCohortCompressedCapGeometry
import Theorems.RectangleTilingsRoutedPhysicalFiller
import Theorems.RectangleTilingsMixedCohortExteriorFill
import Theorems.RectangleTilingsCohortCapFill

/-! Routed compressed cap geometry and a uniform stretched primitive count. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem disjoint_cells_compressCutBox {S : Fin 3 → Finset ℤ} {M : ℕ+} {keep : ℕ}
    (C : ∀ i, FiniteCutCompression (S i) M keep) {A B : HalfOpenLatticeBox 3}
    (hA : UsesCuts S A) (hB : UsesCuts S B)
    (hAPos : ∀ j, A.lower j < A.upper j) (hBPos : ∀ j, B.lower j < B.upper j)
    (hd : Disjoint A.cells B.cells) :
    Disjoint (compressCutBox C A).cells (compressCutBox C B).cells := by
  have hs := compressCutBox_separated C hA hB (le_refl (0 : ℤ)) (Int.natCast_nonneg keep)
    (HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hAPos hBPos hd)
  apply Set.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (hs.disjoint_finsetCells le_rfl)
    (((compressCutBox C A).mem_finsetCells_iff u).mpr hu)
    (((compressCutBox C B).mem_finsetCells_iff u).mpr hv)

private theorem finset_puncture_chargeCatalogue {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (M : ℕ+) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι : Type} (old : Finset ι) (H : ι → HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 3)
    {N : ℕ} (hCount : old.card ≤ N)
    (hDis : (old : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells))
    (hSub : ∀ p ∈ old, (H p).finsetCells ⊆ B.finsetCells) :
    finiteRegionCharge Q (B.finsetCells \ old.biUnion (fun p => (H p).finsetCells)) ∈
      puncturedBoxChargeCatalogueThree Q M N := by
  classical
  let e : Fin old.card ≃ ↥old := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have he : (Finset.univ : Finset (Fin old.card)).biUnion (fun j => (H (e j).val).finsetCells) =
      old.biUnion (fun p => (H p).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => ⟨(e j).val, (e j).property, h⟩,
      fun ⟨p, hp, hu⟩ => ⟨e.symm ⟨p, hp⟩, by simpa using hu⟩⟩
  rw [← he]
  apply hQ.puncturedBox_charge_mem_catalogue_three M M.pos hM hCount
  · intro j _ k _ h
    exact hDis (e j).property (e k).property (fun he => h (e.injective (Subtype.ext he)))
  · exact fun j => hSub _ (e j).property

private theorem frame_avoids_interior {V : Type} {B : V → HalfOpenLatticeBox 3}
    {D : ℕ} (f : FatFaceFrame B D) (A : HalfOpenLatticeBox 3) (v : V)
    (hv : v = f.lowerCell ∨ v = f.upperCell)
    (hGap : ∀ j, (B v).lower j + (D : ℤ) ≤ A.lower j ∧ A.upper j + (D : ℤ) ≤ (B v).upper j) :
    Disjoint f.box.finsetCells A.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv'
  have h := (f.box.mem_finsetCells_iff u).mp hu f.axis
  have h' := (A.mem_finsetCells_iff u).mp hv' f.axis
  rcases hv with rfl | rfl
  · have hc := hGap f.axis
    have hl := f.lowerFace
    have hB := f.boxLower
    omega
  · have hc := hGap f.axis
    have hu := f.upperFace
    have hB := f.boxUpper
    omega

section

variable {V ι : Type} [Fintype V] (B : V → HalfOpenLatticeBox 3)
  (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)
  {M : ℕ+} {keep : ℕ} (C : ∀ i, FiniteCutCompression (cohortChartCuts B old H i) M keep)

theorem region_charge_compress_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hOrd : ∀ t j, (B t).lower j ≤ (B t).upper j)
    (hNested : ∀ t p, p ∈ old t → (H t p).IsNestedIn (B t))
    (hD : ∀ t, (old t : Set ι).PairwiseDisjoint (fun p => (H t p).finsetCells))
    (hD' : ∀ t, (old t : Set ι).PairwiseDisjoint (fun p => (compressCutBox C (H t p)).finsetCells))
    (t : V) :
    finiteRegionCharge Q ((compressCutBox C (B t)).finsetCells \
      (old t).biUnion (fun p => (compressCutBox C (H t p)).finsetCells)) =
      finiteRegionCharge Q ((B t).finsetCells \ (old t).biUnion (fun p => (H t p).finsetCells)) := by
  have hs : (old t).biUnion (fun p => (H t p).finsetCells) ⊆ (B t).finsetCells := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hNested t p hp).finsetCells_subset hu
  have hs' : (old t).biUnion (fun p => (compressCutBox C (H t p)).finsetCells) ⊆
      (compressCutBox C (B t)).finsetCells := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (compressCutBox_nested C (cohortChartCuts_hole B old H t hp) (cohortChartCuts_box B old H t)
      (hNested t p hp)).finsetCells_subset hu
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hs', finiteRegionCharge_sdiff_of_subset _ _ _ hs,
    finiteRegionCharge_compressCutBox_eq C hQ hM (cohortChartCuts_box B old H t) (hOrd t)]
  apply congrArg (fun x : RectangleChargeRing Q => finiteRegionCharge Q (B t).finsetCells - x)
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion (hD' t), Finset.sum_biUnion (hD t)]
  exact Finset.sum_congr rfl (fun p hp => finiteRegionCharge_compressCutBox_eq C hQ hM
    (cohortChartCuts_hole B old H t hp) (fun j => (hNested t p hp j).2.1))

end

/-- A neutral bounded-count chart with bounded separated interior
holes admits a uniform count of auxiliary upper primitives. Only its
compressed representative is sent to the positive D3 filler.
Stretching afterward exactly restores all original cuts. -/
theorem exists_uniform_auxiliaryCap_primitiveCover (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ)
    (hc : width ≤ c) (hd : width ≤ d) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (N oldCount oldBound : ℕ),
      ∃ fat margin bound : ℕ, 0 < fat ∧ 0 < margin ∧
      ∀ {V ι : Type} [Fintype V]
        (B : V → HalfOpenLatticeBox 3) (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3),
        Fintype.card V ≤ N → (∀ v, (old v).card ≤ oldCount) →
        (Pairwise fun v w => Disjoint (B v).cells (B w).cells) →
        (∀ v j, (fat : ℤ) ≤ (B v).upper j - (B v).lower j) →
        (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
          (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
        (∀ v p, p ∈ old v → ∀ j, (B v).lower j + (margin : ℤ) ≤ (H v p).lower j ∧
          (H v p).upper j + (margin : ℤ) ≤ (B v).upper j) →
        (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (margin : ℤ)) →
        ∀ root : V, (∀ v, Relation.ReflTransGen (fun v w => FatRectangularFaceAdjacent fat (B v) (B w)) root v) →
        finiteRegionCharge (auxiliaryBarPalette M c d) (cohortPuncturedCells B old H) = 0 →
        Nonempty (AuxiliaryBasePrimitiveCover M width bound (cohortPuncturedCells B old H)) := by
  classical
  let Q := auxiliaryBarPalette M c d
  have hQ : TwoAxisCondition Q := auxiliaryBarPalette_twoAxisCondition M c d hcd
  obtain ⟨D, _, solve⟩ := hQ.exists_routedFatComplex_physicalHole_fill_three
  let period : ℕ+ := ⟨(M : ℕ) * (c : ℕ) * (d : ℕ) * (D + 1),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos) (by omega)⟩
  have hBase : 0 < (M : ℕ) * (c : ℕ) * (d : ℕ) := Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos
  have hDM : D ≤ (period : ℕ) := by
    have hOne : 1 ≤ (M : ℕ) * (c : ℕ) * (d : ℕ) := hBase
    exact (Nat.le_succ D).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (D + 1) hOne)
  have hDiv : (M : ℕ) ∣ (period : ℕ) :=
    ((dvd_mul_right _ (c : ℕ)).trans (dvd_mul_right _ (d : ℕ))).trans (dvd_mul_right _ _)
  have hSide : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ) :=
    fun R hR j => (auxiliaryBar_commonPeriod M c d hR j).trans (dvd_mul_right _ _)
  obtain ⟨minimum, a, hMin, haA, _, solve⟩ := solve period hSide hDM
  refine ⟨minimum, hMin, ?_⟩
  intro N oldCount oldBound
  let catalogue := puncturedBoxChargeCatalogueThree Q period oldCount
  obtain ⟨K, gap, room, solve⟩ := solve N oldCount oldBound catalogue
  let reach := a * (period : ℕ) + gap
  let span := 2 * gap + K * (a * (period : ℕ) + period + gap)
  let fat := room + 2 * reach + span + 1
  let keep := fat + reach + oldBound + 1
  let bound := (compressedCohortBoundingCube period keep N oldCount).finsetCells.card
  have hA : 0 < a := hMin.trans_le haA
  have hReach : 0 < reach := (Nat.mul_pos hA period.pos).trans_le (Nat.le_add_right _ _)
  have hFat : 0 < fat := by dsimp [fat]; omega
  refine ⟨fat, reach, bound, hFat, hReach, ?_⟩
  intro V ι _ B old H hN hCount hDis hWide hOldSize hInterior hApart root hConn hZero
  have hKeep : 0 < keep := by dsimp [keep]; omega
  have hCut (j : Fin 3) := exists_finiteCutCompression (cohortChartCuts B old H j) period keep hKeep
  let C (j : Fin 3) := Classical.choice (hCut j)
  let B' (v : V) := compressCutBox C (B v)
  let H' (v : V) (p : ι) := compressCutBox C (H v p)
  have hfKeep : (fat : ℤ) ≤ keep := by dsimp [keep]; omega
  have hrKeep : (reach : ℤ) ≤ keep := by dsimp [keep]; omega
  have hOldKeep : (oldBound : ℤ) ≤ keep := by dsimp [keep]; omega
  have hOrd (v : V) (j : Fin 3) : (B v).lower j < (B v).upper j := by
    have h := hWide v j
    omega
  have hB' (v : V) (j : Fin 3) : (fat : ℤ) ≤ (B' v).upper j - (B' v).lower j :=
    compressCutBox_width_ge C (cohortChartCuts_box B old H v) fat (Int.natCast_nonneg _) hfKeep j (hWide v j)
  have hDis' : Pairwise (fun t s : V => Disjoint (B' t).cells (B' s).cells) :=
    fun t s h => disjoint_cells_compressCutBox C (cohortChartCuts_box B old H t) (cohortChartCuts_box B old H s)
      (hOrd t) (hOrd s) (hDis h)
  have hNested (v : V) (p : ι) (hp : p ∈ old v) : (H v p).IsNestedIn (B v) := by
    intro j
    have hs := hOldSize v p hp j
    have hw := hInterior v p hp j
    omega
  have hNested' (v : V) (p : ι) (hp : p ∈ old v) : (H' v p).IsNestedIn (B' v) :=
    compressCutBox_nested C (cohortChartCuts_hole B old H v hp) (cohortChartCuts_box B old H v) (hNested v p hp)
  have hSize' (v : V) (p : ι) (hp : p ∈ old v) (j : Fin 3) :
      (minimum : ℤ) ≤ (H' v p).upper j - (H' v p).lower j ∧
        (H' v p).upper j - (H' v p).lower j ≤ (oldBound : ℤ) := by
    change (minimum : ℤ) ≤ (compressCutBox C (H v p)).upper j - (compressCutBox C (H v p)).lower j ∧ _
    rw [compressCutBox_width_eq_of_le C (cohortChartCuts_hole B old H v hp) j (hNested v p hp j).2.1
      ((hOldSize v p hp j).2.trans hOldKeep)]
    exact hOldSize _ _ hp j
  have hGap' (v : V) (p : ι) (hp : p ∈ old v) (j : Fin 3) :
      (B' v).lower j + (reach : ℤ) ≤ (H' v p).lower j ∧
        (H' v p).upper j + (reach : ℤ) ≤ (B' v).upper j := by
    have hl := ((C j).distances _ (cohortChartCuts_box B old H v j).1
      _ (cohortChartCuts_hole B old H v hp j).1 (hNested v p hp j).1).1
    have hu := ((C j).distances _ (cohortChartCuts_hole B old H v hp j).2
      _ (cohortChartCuts_box B old H v j).2 (hNested v p hp j).2.2).1
    have he := hInterior v p hp j
    dsimp only [B', H', compressCutBox]
    omega
  have hSep' (v : V) : (old v : Set ι).Pairwise fun p q => (H' v p).SeparatedBy (H' v q) (reach : ℤ) :=
    fun _ hp _ hq h => compressCutBox_separated C (cohortChartCuts_hole B old H v hp)
      (cohortChartCuts_hole B old H v hq) (Int.natCast_nonneg _) hrKeep (hApart v hp hq h)
  have hq (v : V) :
      finiteRegionCharge Q ((B' v).finsetCells \ (old v).biUnion (fun p => (H' v p).finsetCells)) =
        finiteRegionCharge Q ((B v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)) := by
    exact region_charge_compress_eq B old H C hQ hSide (fun v j => (hOrd v j).le) hNested
      (fun v _ hp _ hq h => (hApart v hp hq h).disjoint_finsetCells (Int.natCast_nonneg _))
      (fun v _ hp _ hq h => (hSep' v hp hq h).disjoint_finsetCells (Int.natCast_nonneg _)) v
  let U := cohortPuncturedCells B' old H'
  have hZero' : finiteRegionCharge Q U = 0 := by
    rw [← hZero]
    unfold U cohortPuncturedCells
    change finiteRegionCharge Q (Finset.univ.biUnion _) = finiteRegionCharge Q (Finset.univ.biUnion _)
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion (fun t _ s _ h =>
        (Finset.disjoint_left.mpr fun u ht hs => Set.disjoint_left.mp (hDis' h)
          (((B' t).mem_finsetCells_iff u).mp ht) (((B' s).mem_finsetCells_iff u).mp hs)).mono
            Finset.sdiff_subset Finset.sdiff_subset),
      Finset.sum_biUnion (fun t _ s _ h =>
        (Finset.disjoint_left.mpr fun u ht hs => Set.disjoint_left.mp (hDis h)
          (((B t).mem_finsetCells_iff u).mp ht) (((B s).mem_finsetCells_iff u).mp hs)).mono
            Finset.sdiff_subset Finset.sdiff_subset)]
    exact Finset.sum_congr rfl (fun t _ => hq t)
  let adj (t s : V) := FatRectangularFaceAdjacent (fat : ℤ) (B t) (B s)
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hFrame : ((2 * reach + span : ℕ) : ℤ) ≤ fat := by dsimp [fat]; omega
  obtain ⟨F, hF⟩ := exists_cohortRoutingFrames B' fat hB' reach span hFrame
  let frame (t s : V) (hts : t < s) (he : adj t s) :=
    F t s hts (compressCutBox_fatFace C (cohortChartCuts_box B old H t) (cohortChartCuts_box B old H s)
      (Int.natCast_nonneg _) hfKeep he)
  have hGap : (gap : ℤ) ≤ reach := by exact_mod_cast (show gap ≤ reach by dsimp [reach]; omega)
  have hMinRoom : (room : ℤ) ≤ fat := by dsimp [fat]; omega
  have hTiling : FiniteRegionTiling Q U := by
    apply solve B' old H' hN hDis' (fun t j => hMinRoom.trans (hB' t j)) hCount hNested' hSize'
      (fun t p hp j => by
        have h := hGap' t p hp j
        exact ⟨Or.inr (by omega), Or.inr (by omega)⟩)
      (fun t p hp q hq h => by
        rcases hSep' t hp hq h with ⟨j, h | h⟩
        · exact ⟨j, Or.inl (by omega)⟩
        · exact ⟨j, Or.inr (by omega)⟩)
      adj root (fun _ _ h => fatRectangularFaceAdjacent_symm fat h) hConn ?_ hZero' frame ?_ ?_
    · intro t
      rw [hq t]
      exact finset_puncture_chargeCatalogue hQ period hSide (old t) (H t) (B t) (hCount t)
        (fun _ hp _ hq h => (hApart t hp hq h).disjoint_finsetCells (Int.natCast_nonneg _))
        (fun p hp => (hNested t p hp).finsetCells_subset)
    · intro t s hLt hAdj j hj
      exact_mod_cast hF t s hLt _ j hj
    · intro t s hLt hAdj
      let f := (frame t s hLt hAdj).frame
      apply Finset.disjoint_left.mpr
      intro u hu hv
      have hx (w : V) (he : w = f.lowerCell ∨ w = f.upperCell)
          (hw : u ∈ (old w).biUnion (fun p => (H' w p).finsetCells)) : False := by
        obtain ⟨p, hp, hw⟩ := Finset.mem_biUnion.mp hw
        exact Finset.disjoint_left.mp (frame_avoids_interior f (H' w p) w he (hGap' w p hp)) hu hw
      rcases (frame t s hLt hAdj).incident with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases Finset.mem_union.mp hv with ht | hs
      · exact hx t (Or.inl h₁.symm) ht
      · exact hx s (Or.inr h₂.symm) hs
      · exact hx t (Or.inr h₂.symm) ht
      · exact hx s (Or.inl h₁.symm) hs
  obtain ⟨tiles, hTiles, hCover⟩ := hTiling
  have hMax : tiles.card ≤ bound :=
    finiteTileCount_le_regionCard tiles hTiles (hCover.symm ▸
      compressed_puncturedCells_subset_cube B old H C hN hCount)
  let φ := fun j => (C j).stretch
  let cover := AuxiliaryBasePrimitiveCover.stretchAuxiliaryTiles M c d width bound period hc hd hDiv φ
    (fun j => (C j).mono) (fun j => (C j).admissible) tiles hMax hTiles
  have he : stretchRegion φ (tiles.biUnion AnchoredBox.finsetCells) = cohortPuncturedCells B old H := by
    rw [hCover]
    exact stretch_compressed_puncturedCells B old H C
  exact ⟨cover.castRegion he⟩

open ProjectedArray in
/-- In the actual upper cohort chart, the bounded interior holes
are precisely the selected output arrays. Their uniform primitive
cover depends on the size of the chart and on the array bound. -/
theorem exists_uniform_actualAuxiliaryCap_primitiveCover {P : Finset (Box 4)}
    (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ) (hc : width ≤ c) (hd : width ≤ d)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → ∀ coreBound arrayBound : ℕ,
      ∃ fat margin bound : ℕ, 0 < fat ∧ 0 < margin ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {Lyt : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch Lyt}
        (X : ProtectedCohortExterior Lyt branch)
        (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window),
        Fintype.card (X.UpperSlot chart) ≤ coreBound → (fat : ℤ) ≤ g →
        ∀ (root cap : V), (∀ v, Relation.ReflTransGen Lyt.roomAdjacent root v) →
        ∀ (i : Fin 4) (front clearance coreWidth : ℕ), margin ≤ clearance →
          (core : CohortCoreCover M coreWidth X.lowerCore) →
          ∀ A : PhysicalCohortArrayPattern P M i X.physicalInput (Lyt.roomCore cap) a clearance front arrayBound,
          Nonempty (AuxiliaryBasePrimitiveCover M width bound (X.inner \ A.region)) := by
  obtain ⟨minimum, hMin, solve⟩ := exists_uniform_auxiliaryCap_primitiveCover M c d hcd width hc hd
  refine ⟨minimum, hMin, ?_⟩
  intro a ha coreBound arrayBound
  obtain ⟨fat, margin, bound, hFat, hMargin, solve⟩ := solve coreBound arrayBound (a * (M : ℕ))
  refine ⟨fat, margin, bound, hFat, hMargin, ?_⟩
  intro V E I _ _ _ g Lyt branch X chart hCount hWide root cap hConn i front clearance coreWidth hClear core A
  have hg : 0 < g := (Int.ofNat_lt.mpr hFat).trans_le hWide
  let B := X.upperBox chart
  let old := X.capArrayIndices chart cap A
  let H (_ : X.UpperSlot chart) (p : Fin A.count) := arrayFootprint i (A.array p) a
  have hEq : cohortPuncturedCells B old H = X.inner \ A.region := X.upper_punctured_cover_eq chart cap A hg
  have hQ : finiteRegionCharge (auxiliaryBarPalette M c d) (cohortPuncturedCells B old H) = 0 := by
    rw [hEq]
    exact X.upper_auxiliaryCharge_zero hg cap A core c d hcd
  have hSep : Pairwise (fun v w => Disjoint (B v).cells (B w).cells) := by
    intro v w h
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (X.upperBox_pairwiseDisjoint chart hg h)
      (((B v).mem_finsetCells_iff u).mpr hu) (((B w).mem_finsetCells_iff u).mpr hv)
  have hSize (p : Fin A.count) (j : Fin 3) :
      (minimum : ℤ) ≤ (arrayFootprint i (A.array p) a).upper j - (arrayFootprint i (A.array p) a).lower j ∧
        (arrayFootprint i (A.array p) a).upper j - (arrayFootprint i (A.array p) a).lower j ≤ (a * (M : ℕ) : ℕ) := by
    obtain ⟨n, hn, he⟩ := X.capArray_macroWidths cap A hM p j
    rw [he]
    have hone : 1 ≤ (n : ℕ) := n.pos
    have hs : a ≤ a * (n : ℕ) := by simpa only [mul_one] using Nat.mul_le_mul_left a hone
    exact ⟨by exact_mod_cast ha.trans hs, by exact_mod_cast Nat.mul_le_mul_left a hn⟩
  have hGap : (margin : ℤ) ≤ clearance := by exact_mod_cast hClear
  obtain ⟨cover⟩ := solve B old H hCount (X.capArrayIndices_count chart cap A) hSep
    (fun t j => hWide.trans (X.upperBox_width chart t j)) (fun _ p _ => hSize p)
    (fun t p hp j => by
      have h : (B t).lower j + (clearance : ℤ) ≤ (H t p).lower j ∧
          (H t p).upper j + (clearance : ℤ) ≤ (B t).upper j :=
        (X.capArray_geometry chart cap A hp).2 j
      omega)
    (fun _ p _ q _ hpq => by
      change (arrayFootprint i (A.array p) a).SeparatedBy (arrayFootprint i (A.array q) a) (margin : ℤ)
      obtain ⟨j, h | h⟩ := A.separated p q hpq
      · exact ⟨j, Or.inl (by omega)⟩
      · exact ⟨j, Or.inr (by omega)⟩)
    ⟨none, Lyt.roomCoreSlot root⟩
    (fun t => (X.upperConnected chart root hConn t).mono (fun _ _ ⟨j, h, hW⟩ =>
      ⟨j, h, fun k hk => hWide.trans (hW k hk)⟩)) hQ
  exact ⟨cover.castRegion hEq⟩

end ContinuousRectangleTilings

